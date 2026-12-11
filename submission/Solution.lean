import Mathlib

namespace PC003844

open MeasureTheory
open scoped ComplexOrder Kronecker Matrix

noncomputable section

abbrev UnitaryOn (I : Type) [Fintype I] [DecidableEq I] := ↥(Matrix.unitaryGroup I ℂ)

private lemma norm_entry_bound {I : Type} [Fintype I] [DecidableEq I]
    (u : UnitaryOn I) (a b : I) : ‖u.val a b‖ ≤ 1 := by
  let M : Matrix I I ℂ := u.val
  have hu : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.property
  have hsum : ∑ j, ‖M a j‖ ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj',
      ← Complex.ofReal_pow] using congrArg (fun N : Matrix I I ℂ => (N a a).re) hu
  have hle := Finset.single_le_sum (f := fun j => ‖M a j‖ ^ 2)
    (fun j _ => sq_nonneg ‖M a j‖) (Finset.mem_univ b)
  rw [hsum] at hle
  change ‖M a b‖ ≤ 1
  nlinarith [norm_nonneg (M a b)]

instance unitaryCompactSpace (I : Type) [Fintype I] [DecidableEq I] : CompactSpace (UnitaryOn I) := by
  apply isCompact_iff_compactSpace.mp
  have hcompact := isCompact_univ_pi (fun _ : I =>
    isCompact_univ_pi (fun _ : I => isCompact_closedBall (0 : ℂ) 1))
  refine hcompact.of_isClosed_subset (isClosed_unitary (R := Matrix I I ℂ)) ?_
  intro M hM
  refine Set.mem_pi.mpr fun a _ => Set.mem_pi.mpr fun b _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_bound ⟨M, hM⟩ a b

instance unitarySecondCountable (I : Type) [Fintype I] [DecidableEq I] :
    SecondCountableTopology (UnitaryOn I) := by
  let _ : SecondCountableTopology (Matrix I I ℂ) := inferInstanceAs (SecondCountableTopology (I → I → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

def unitaryHaar (I : Type) [Fintype I] [DecidableEq I] : Measure (UnitaryOn I) :=
  Measure.haarMeasure ⊤

instance unitaryHaar_isProbability (I : Type) [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (unitaryHaar I) := ⟨Measure.haarMeasure_self⟩

abbrev BasisWord (n q : ℕ) := Fin n → Fin q
abbrev CircuitMatrix (n q : ℕ) := Matrix (BasisWord n q) (BasisWord n q) ℂ
abbrev Bond (n s : ℕ) := {j : Fin n // (j : ℕ) + 1 < n ∧ (j : ℕ) % 2 = s % 2}

def rightSite {n s : ℕ} (j : Bond n s) : Fin n := ⟨(j.val : ℕ) + 1, j.property.left⟩

abbrev GateSlot (n t : ℕ) := (s : Fin t) × Bond n s
abbrev GateSample (n q t : ℕ) := GateSlot n t → UnitaryOn (Fin q × Fin q)

def gateMeasure (n q t : ℕ) : Measure (GateSample n q t) :=
  Measure.pi (fun _ => unitaryHaar (Fin q × Fin q))

instance gateMeasure_isProbability (n q t : ℕ) : IsProbabilityMeasure (gateMeasure n q t) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : GateSlot n t => unitaryHaar (Fin q × Fin q))))

def layerMatrix {n q t : ℕ} (g : GateSample n q t) (s : Fin t) : CircuitMatrix n q := by
  classical
  exact fun a b =>
    if ∀ j : Fin n, (∀ i : Bond n s, j ≠ i.val ∧ j ≠ rightSite i) → a j = b j then
      ∏ i : Bond n s, (g ⟨s, i⟩).val (a i.val, a (rightSite i)) (b i.val, b (rightSite i))
    else 0

theorem continuous_layerMatrix {n q t : ℕ} (s : Fin t) :
    Continuous (fun g : GateSample n q t => layerMatrix g s) := by
  classical
  apply continuous_matrix
  intro a b
  unfold layerMatrix
  split
  · apply continuous_finsetProd
    intro i _
    apply Continuous.matrix_elem
    exact continuous_subtype_val.comp (continuous_apply (⟨s, i⟩ : GateSlot n t))
  · exact continuous_const

def circuit {n q t : ℕ} (g : GateSample n q t) : CircuitMatrix n q :=
  List.foldl (fun A s => layerMatrix g s * A) 1 (List.finRange t)

theorem continuous_circuit (n q t : ℕ) : Continuous (circuit (n := n) (q := q) (t := t)) := by
  unfold circuit
  generalize List.finRange t = layers
  suffices ∀ (f : GateSample n q t → CircuitMatrix n q), Continuous f →
      Continuous (fun g => layers.foldl (fun A s => layerMatrix g s * A) (f g)) from
    this (fun _ => 1) continuous_const
  induction layers with
  | nil => exact fun _ h => h
  | cons s rest ih => exact fun _ h => ih _ ((continuous_layerMatrix s).mul h)

def zeroWord (n q : ℕ) (h : 0 < q) : BasisWord n q := fun _ => ⟨0, h⟩

def collisionMoment (n q t : ℕ) (h : 0 < q) : ℝ :=
  let z := zeroWord n q h
  ∫ g, ‖circuit g z z‖ ^ 4 ∂gateMeasure n q t

def haarCollision (n q : ℕ) : ℝ :=
  let D : ℝ := (q ^ n : ℕ)
  2 / (D * (D + 1))

abbrev TwoCopies (I : Type) := I × I
abbrev ChoiIndex (I : Type) := TwoCopies I × TwoCopies I
abbrev ChoiMatrix (I : Type) := Matrix (ChoiIndex I) (ChoiIndex I) ℂ

def twoCopyChoi {I : Type} (M : Matrix I I ℂ) : ChoiMatrix I :=
  fun x y => (M ⊗ₖ M) x.1 x.2 * star ((M ⊗ₖ M) y.1 y.2)

theorem continuous_twoCopyChoi_entry {I : Type} (a b : ChoiIndex I) :
    Continuous (fun M : Matrix I I ℂ => twoCopyChoi M a b) := by
  simp only [twoCopyChoi, Matrix.kroneckerMap_apply]
  fun_prop

theorem integrable_brickworkChoi_entry (n q t : ℕ) (a b : ChoiIndex (BasisWord n q)) :
    Integrable (fun g => twoCopyChoi (circuit g) a b) (gateMeasure n q t) :=
  Continuous.integrable_of_hasCompactSupport
    ((continuous_twoCopyChoi_entry a b).comp (continuous_circuit n q t))
    (HasCompactSupport.of_compactSpace _)

theorem integrable_haarChoi_entry (n q : ℕ) (a b : ChoiIndex (BasisWord n q)) :
    Integrable (fun U : UnitaryOn (BasisWord n q) => twoCopyChoi U.val a b)
      (unitaryHaar (BasisWord n q)) :=
  Continuous.integrable_of_hasCompactSupport
    ((continuous_twoCopyChoi_entry a b).comp continuous_subtype_val)
    (HasCompactSupport.of_compactSpace _)

def brickworkChoi (n q t : ℕ) : ChoiMatrix (BasisWord n q) := fun x y =>
  ∫ g, twoCopyChoi (circuit g) x y ∂gateMeasure n q t

def haarChoi (n q : ℕ) : ChoiMatrix (BasisWord n q) := fun x y =>
  ∫ u : UnitaryOn (BasisWord n q), twoCopyChoi u.val x y ∂unitaryHaar (BasisWord n q)

def IsRelativeTwoDesign (n q t : ℕ) (δ : ℝ) : Prop :=
  (brickworkChoi n q t - (1 - δ) • haarChoi n q).PosSemidef ∧
    ((1 + δ) • haarChoi n q - brickworkChoi n q t).PosSemidef

end
end PC003844

/- PC-3844 proof development -/



namespace PC003844

open scoped BigOperators

noncomputable section

def spin (b : Bool) : ℝ := if b then 1 else -1

theorem spin_sq (b : Bool) : spin b ^ 2 = 1 := by
  cases b <;> norm_num [spin]

def edgeWeight (r : ℝ) (a b : Bool) : ℝ := 1 + r * spin a * spin b

/-- The Ising path before conditioning on the right endpoint. -/
def edgeStep (r : ℝ) (a b : Bool) : ℝ := edgeWeight r a b / 2

private theorem sum_two_spins (f : Bool → ℝ) :
    ∑ b : Bool, f b = f false + f true := by
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [h]
  simp

theorem sum_edgeStep (r : ℝ) (a : Bool) : ∑ b : Bool, edgeStep r a b = 1 := by
  rw [sum_two_spins]
  simp [edgeStep, edgeWeight, spin]
  ring

theorem edgeStep_pos {r : ℝ} (hr : |r| < 1) (a b : Bool) : 0 < edgeStep r a b := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hr
  cases a <;> cases b <;> simp [edgeStep, edgeWeight, spin] <;> linarith

theorem edgeStep_comp (r v : ℝ) (a b : Bool) :
    (∑ c : Bool, edgeStep r a c * edgeStep v c b) = edgeStep (r * v) a b := by
  rw [sum_two_spins]
  cases a <;> cases b <;> norm_num [edgeStep, edgeWeight, spin] <;> ring

def heatBath (r : ℝ) (a b c : Bool) : ℝ :=
  edgeStep r a c * edgeStep r c b / edgeStep (r ^ 2) a b

theorem heatBath_eq {r : ℝ} (hr : |r| < 1) (a b c : Bool) :
    heatBath r a b c = 1 / 2 + r / (2 * (1 + r ^ 2)) * spin c * (spin a + spin b) := by
  have h₁ : 0 < 1 + r ^ 2 := by positivity
  have h₂ : 0 < 1 - r ^ 2 := by
    have h := abs_lt.mp hr
    nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith : 0 < 1 + r)]
  have h₂' : 0 < 1 + -(r ^ 2) := by linarith
  cases a <;> cases b <;> cases c <;>
    norm_num [heatBath, edgeStep, edgeWeight, spin] <;>
    ring_nf <;> field_simp [h₁.ne', h₂.ne', h₂'.ne'] <;> ring

theorem heatBath_mean {r : ℝ} (hr : |r| < 1) (a b : Bool) :
    ∑ c : Bool, heatBath r a b c * spin c =
      r / (1 + r ^ 2) * (spin a + spin b) := by
  rw [sum_two_spins]
  simp only [heatBath_eq hr, spin, Bool.false_eq_true, ite_false, ite_true]
  field_simp [(show 0 < 1 + r ^ 2 by positivity).ne']
  ring

/-- The conditional mean at the middle site of a two-step Ising bridge. -/
def bridgeMean (r v : ℝ) (a : Bool) : ℝ :=
  (∑ b : Bool, spin b * edgeStep r a b * edgeStep v b true) /
    edgeStep (r * v) a true

theorem bridgeMean_eq (r v : ℝ) (a : Bool) :
    bridgeMean r v a = (spin a * r + v) / (1 + spin a * r * v) := by
  unfold bridgeMean
  rw [sum_two_spins]
  have hn : spin false * edgeStep r a false * edgeStep v false true +
      spin true * edgeStep r a true * edgeStep v true true = (spin a * r + v) / 2 := by
    simp [spin, edgeStep, edgeWeight]
    ring
  rw [hn]
  have hd : edgeStep (r * v) a true = (1 + spin a * r * v) / 2 := by
    simp only [edgeStep, edgeWeight, show spin true = 1 by rfl, mul_one]
    ring
  rw [hd, div_div_div_cancel_right₀ two_ne_zero]

theorem bridgeMean_diff_bound {r v : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hv : 0 ≤ v) (hv₁ : v < 1) :
    0 ≤ bridgeMean r v true - bridgeMean r v false ∧
    bridgeMean r v true - bridgeMean r v false ≤ 2 * r := by
  rw [bridgeMean_eq, bridgeMean_eq]
  have huv : r * v < 1 := (mul_le_of_le_one_right hr hv₁.le).trans_lt hr₁
  have hr₂ : r ^ 2 ≤ 1 := by nlinarith
  have hv₂ : v ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - (r * v) ^ 2 := by
    have h := mul_nonneg hr hv
    nlinarith
  have he :
      (spin true * r + v) / (1 + spin true * r * v) -
        (spin false * r + v) / (1 + spin false * r * v) =
      2 * r * (1 - v ^ 2) / (1 - (r * v) ^ 2) := by
    have hplus : 0 < 1 + r * v := by positivity
    have hminus : 0 < 1 - r * v := by linarith
    have hfactor : 1 - (r * v) ^ 2 = (1 + r * v) * (1 - r * v) := by ring
    simp only [spin, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul]
    rw [← sub_eq_add_neg, hfactor]
    field_simp [hplus.ne', hminus.ne']
    ring
  rw [he]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hpos.le
  · apply (div_le_iff₀ hpos).mpr
    have hsq : (r * v) ^ 2 ≤ v ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg v) hr₂
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) (by positivity)

end

end PC003844

#print axioms PC003844.heatBath_mean
#print axioms PC003844.edgeStep_comp
#print axioms PC003844.bridgeMean_diff_bound


namespace PC003844

noncomputable section

open Real

/-- The derivative of the change in log expectation between adjacent heat baths. -/
def responseSlope (s u : ℝ) : ℝ :=
  (s ^ 2 - 1) * u / ((1 + u) * (1 + s ^ 2 * u))

def coupling (s : ℝ) : ℝ := (s - 1) / (s + 1)

theorem responseSlope_nonneg {s u : ℝ} (hs : 1 < s) (hu : 0 < u) :
    0 ≤ responseSlope s u := by
  have hs₂ : 0 ≤ s ^ 2 - 1 := by nlinarith
  exact div_nonneg (mul_nonneg hs₂ hu.le) (by positivity)

theorem responseSlope_gap {s u : ℝ} (hs : 1 < s) (hu : 0 < u) :
    coupling s - responseSlope s u =
      coupling s * (s * u - 1) ^ 2 / ((1 + u) * (1 + s ^ 2 * u)) := by
  have h₁ : 0 < 1 + u := by positivity
  have h₂ : 0 < 1 + s ^ 2 * u := by positivity
  have h₃ : 0 < s + 1 := by linarith
  unfold coupling responseSlope
  field_simp [h₁.ne', h₂.ne', h₃.ne']
  ring

theorem responseSlope_lt {s u : ℝ} (hs : 1 < s) (hu : 0 < u) (h : s * u ≠ 1) :
    responseSlope s u < coupling s := by
  have hc : 0 < coupling s := div_pos (sub_pos.mpr hs) (by linarith)
  have hsq : 0 < (s * u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hgap := responseSlope_gap hs hu
  have hpos : 0 <
      coupling s * (s * u - 1) ^ 2 / ((1 + u) * (1 + s ^ 2 * u)) :=
    div_pos (mul_pos hc hsq) (by positivity)
  linarith

theorem responseSlope_le_exp {s : ℝ} (hs : 1 < s) (x : ℝ) :
    responseSlope s (Real.exp x) ≤ responseSlope s 1 * Real.exp |x| := by
  let u := Real.exp x
  have hu : 0 < u := Real.exp_pos _
  have hn : 0 ≤ (s ^ 2 - 1) * u := mul_nonneg (by nlinarith) hu.le
  have h₂ : 0 ≤ s ^ 2 := sq_nonneg s
  by_cases hx : 0 ≤ x
  · have ho : 1 ≤ u := by simpa [u] using Real.exp_le_exp.mpr hx
    have hd : 2 * (1 + s ^ 2) ≤ (1 + u) * (1 + s ^ 2 * u) :=
      mul_le_mul (by linarith) (by nlinarith [mul_nonneg h₂ (sub_nonneg.mpr ho)])
        (by positivity) (by linarith)
    rw [abs_of_nonneg hx]
    change (s ^ 2 - 1) * u / ((1 + u) * (1 + s ^ 2 * u)) ≤ responseSlope s 1 * u
    calc
      _ ≤ (s ^ 2 - 1) * u / (2 * (1 + s ^ 2)) :=
        div_le_div_of_nonneg_left hn (by positivity) hd
      _ = responseSlope s 1 * u := by norm_num [responseSlope, div_mul_eq_mul_div]
  · have ho : u ≤ 1 := by simpa [u] using Real.exp_le_exp.mpr (le_of_not_ge hx)
    have hd : 2 * u * ((1 + s ^ 2) * u) ≤ (1 + u) * (1 + s ^ 2 * u) :=
      mul_le_mul (by linarith) (by nlinarith)
        (by positivity) (by positivity)
    rw [abs_of_neg (lt_of_not_ge hx), Real.exp_neg]
    change (s ^ 2 - 1) * u / ((1 + u) * (1 + s ^ 2 * u)) ≤ responseSlope s 1 * u⁻¹
    calc
      _ ≤ (s ^ 2 - 1) * u / (2 * u * ((1 + s ^ 2) * u)) :=
        div_le_div_of_nonneg_left hn (by positivity) hd
      _ = responseSlope s 1 * u⁻¹ := by
        unfold responseSlope
        field_simp [hu.ne', (show 0 < 1 + s ^ 2 by positivity).ne']
        ring

def logResponse (s x : ℝ) : ℝ :=
  (Real.log (1 + s ^ 2 * Real.exp x) - Real.log (1 + Real.exp x)) -
    (Real.log (1 + s ^ 2) - Real.log 2)

@[simp] theorem logResponse_zero (s : ℝ) : logResponse s 0 = 0 := by
  norm_num [logResponse]

theorem hasDerivAt_logResponse (s x : ℝ) :
    HasDerivAt (logResponse s) (responseSlope s (Real.exp x)) x := by
  have h₁ : 0 < 1 + s ^ 2 * Real.exp x := by positivity
  have h₂ : 0 < 1 + Real.exp x := by positivity
  have h := ((Real.hasDerivAt_exp x).const_mul (s ^ 2)).const_add 1
  have g := (Real.hasDerivAt_exp x).const_add 1
  have hh := ((h.log h₁.ne').sub (g.log h₂.ne')).sub_const
    (Real.log (1 + s ^ 2) - Real.log 2)
  convert hh using 1 <;> try rfl
  unfold responseSlope
  field_simp [h₁.ne', h₂.ne']
  ring

/-- The local log distortion has its sharp small-oscillation linear coefficient. -/
theorem abs_logResponse_le {s : ℝ} (hs : 1 < s) (x : ℝ) :
    |logResponse s x| ≤ responseSlope s 1 * Real.exp |x| * |x| := by
  let I := Set.Icc (-|x|) |x|
  have hz : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hx : x ∈ I := ⟨neg_abs_le _, le_abs_self _⟩
  have hb (y : ℝ) (hy : y ∈ I) :
      ‖responseSlope s (Real.exp y)‖ ≤ responseSlope s 1 * Real.exp |x| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (responseSlope_nonneg hs (Real.exp_pos _))]
    have habs : |y| ≤ |x| := abs_le.mpr hy
    exact (responseSlope_le_exp hs y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habs)
        (responseSlope_nonneg hs one_pos))
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hasDerivAt_logResponse s y).hasDerivWithinAt) hb hz hx
  simpa [Real.norm_eq_abs] using h

private theorem logResponse_lipschitz {s : ℝ} (hs : 1 < s) (x y : ℝ) :
    |logResponse s y - logResponse s x| ≤ coupling s * |y - x| := by
  have hc : 0 ≤ coupling s := div_nonneg (by linarith) (by linarith)
  have hb (z : ℝ) (_ : z ∈ (Set.univ : Set ℝ)) :
      ‖responseSlope s (Real.exp z)‖ ≤ coupling s := by
    rw [Real.norm_eq_abs, abs_of_nonneg (responseSlope_nonneg hs (Real.exp_pos _))]
    have h := responseSlope_gap hs (Real.exp_pos z)
    have hn : 0 ≤ coupling s * (s * Real.exp z - 1) ^ 2 /
        ((1 + Real.exp z) * (1 + s ^ 2 * Real.exp z)) := by positivity
    linarith
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_logResponse s z).hasDerivWithinAt) hb (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using h

private theorem abs_logResponse_bounded {s : ℝ} (hs : 1 < s) (x : ℝ) :
    |logResponse s x| ≤ Real.log (s ^ 2) := by
  have hs₂ : 1 ≤ s ^ 2 := by nlinarith
  have hrange (u : ℝ) (hu : 0 < u) :
      0 ≤ Real.log (1 + s ^ 2 * u) - Real.log (1 + u) ∧
      Real.log (1 + s ^ 2 * u) - Real.log (1 + u) ≤ Real.log (s ^ 2) := by
    have h₁ : 0 < 1 + u := by positivity
    have h₂ : 0 < 1 + s ^ 2 * u := by positivity
    rw [← Real.log_div h₂.ne' h₁.ne']
    constructor
    · apply Real.log_nonneg
      apply (le_div_iff₀ h₁).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hs₂) hu.le]
    · apply (Real.log_le_log_iff (div_pos h₂ h₁) (by positivity)).mpr
      apply (div_le_iff₀ h₁).mpr
      nlinarith
  have hx := hrange (Real.exp x) (Real.exp_pos _)
  have h0 : 0 ≤ Real.log (1 + s ^ 2) - Real.log 2 ∧
      Real.log (1 + s ^ 2) - Real.log 2 ≤ Real.log (s ^ 2) := by
    simpa only [mul_one, show (1 : ℝ) + 1 = 2 by norm_num] using hrange 1 one_pos
  unfold logResponse
  exact abs_le.mpr ⟨by linarith [hx.1, h0.2], by linarith [hx.2, h0.1]⟩

/-- The two adjacent Bernoulli log expectations have a uniform secant bound below coupling. -/
theorem exists_logResponse_contraction {s : ℝ} (hs : 1 < s) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < coupling s ∧ ∀ x, |logResponse s x| ≤ κ * |x| := by
  let r := coupling s
  let ν := responseSlope s 1
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hν : 0 < ν := by
    apply div_pos
    · nlinarith
    · positivity
  have hνr : ν < r :=
    responseSlope_lt hs one_pos (by simpa using hs.ne')
  let C := (ν + r) / 2
  have hCν : ν < C := by dsimp [C]; linarith
  have hCr : C < r := by dsimp [C]; linarith
  have hC : 0 < C := hν.trans hCν
  let a := Real.log (C / ν)
  have ha : 0 < a := Real.log_pos ((lt_div_iff₀ hν).mpr (by simpa using hCν))
  have hloc (x : ℝ) (hx : |x| ≤ a) : |logResponse s x| ≤ C * |x| := by
    calc
      _ ≤ ν * Real.exp |x| * |x| := abs_logResponse_le hs x
      _ ≤ ν * Real.exp a * |x| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hν.le) (abs_nonneg x)
      _ = C * |x| := by
        dsimp [a]
        rw [Real.exp_log (div_pos hC hν)]
        field_simp [hν.ne']
  let D := Real.log (s ^ 2)
  have hD : 0 ≤ D := Real.log_nonneg (by nlinarith)
  let T := a + 1 + 2 * D / r
  have hT : 0 < T := by dsimp [T]; positivity
  let cMid := (r - C) * a / T
  have hm : 0 < cMid := div_pos (mul_pos (sub_pos.mpr hCr) ha) hT
  let κ := max C (max (r - cMid) (r / 2))
  refine ⟨κ, hC.le.trans (le_max_left _ _), max_lt hCr (max_lt (by linarith) (by linarith)), ?_⟩
  intro x
  by_cases hxa : |x| ≤ a
  · exact (hloc x hxa).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x))
  by_cases hxT : |x| ≤ T
  · let z := if 0 ≤ x then a else -a
    have hz : |z| = a := by
      dsimp [z]
      split <;> simp [abs_of_pos ha]
    have hxz : |x - z| = |x| - a := by
      dsimp [z]
      split
      · rename_i hx
        rw [abs_of_nonneg hx] at hxa ⊢
        exact abs_of_nonneg (by linarith)
      · rename_i hx
        rw [abs_of_neg (lt_of_not_ge hx)] at hxa ⊢
        rw [abs_of_nonpos (by linarith)]
        ring
    have hscale : cMid * |x| ≤ (r - C) * a := by
      calc
        _ ≤ cMid * T := mul_le_mul_of_nonneg_left hxT hm.le
        _ = (r - C) * a := div_mul_cancel₀ _ hT.ne'
    have htriangle : |logResponse s x| ≤ |logResponse s x - logResponse s z| +
        |logResponse s z| := by
      convert abs_add_le (logResponse s x - logResponse s z) (logResponse s z) using 1
      ring_nf
    calc
      _ ≤ |logResponse s x - logResponse s z| + |logResponse s z| := htriangle
      _ ≤ r * (|x| - a) + C * a := by
        simpa only [hz, hxz] using
          add_le_add (logResponse_lipschitz hs z x) (hloc z (le_of_eq hz))
      _ ≤ (r - cMid) * |x| := by nlinarith
      _ ≤ κ * |x| := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg x)
  · have hDT : D ≤ r / 2 * T := by
      have h := mul_nonneg (show 0 ≤ r / 2 by positivity) (show 0 ≤ a + 1 by positivity)
      dsimp [T]
      rw [mul_add]
      have heq : r / 2 * (2 * D / r) = D := by field_simp [hr.ne']
      linarith
    calc
      _ ≤ D := abs_logResponse_bounded hs x
      _ ≤ r / 2 * T := hDT
      _ ≤ r / 2 * |x| := mul_le_mul_of_nonneg_left (le_of_not_ge hxT) (by positivity)
      _ ≤ κ * |x| := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg x)

/-- A geometric contraction together with a sharp local contraction yields the sharp rate. -/
theorem sharp_decay_of_geometric_bound (u : ℕ → ℝ) {β γ M : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β < 1) (hγ : 0 < γ) (hM : 0 ≤ M)
    (hu : ∀ n, 0 ≤ u n) (h₀ : u 0 ≤ M)
    (hgeom : ∀ n, u (n + 1) ≤ β * u n)
    (hsharp : ∀ n, u (n + 1) ≤ γ * Real.exp (u n) * u n) :
    ∀ n, u n ≤ M * Real.exp (M / (1 - β)) * γ ^ n := by
  have hgeom' (n : ℕ) : u n ≤ M * β ^ n := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
        calc
          _ ≤ β * u n := hgeom n
          _ ≤ β * (M * β ^ n) := mul_le_mul_of_nonneg_left ih hβ
          _ = M * β ^ (n + 1) := by rw [pow_succ]; ring
  let G (n : ℕ) := M * (1 - β ^ n) / (1 - β)
  have hden : 0 < 1 - β := sub_pos.mpr hβ₁
  have hstep (n : ℕ) : G (n + 1) = G n + M * β ^ n := by
    dsimp [G]
    rw [pow_succ]
    field_simp [hden.ne']
    ring
  have huG (n : ℕ) : u n ≤ M * Real.exp (G n) * γ ^ n := by
    induction n with
    | zero => simpa [G] using h₀
    | succ n ih =>
        calc
          _ ≤ γ * Real.exp (u n) * u n := hsharp n
          _ ≤ γ * Real.exp (M * β ^ n) * (M * Real.exp (G n) * γ ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hgeom' n)) hγ.le)
              ih (hu n) (by positivity)
          _ = M * Real.exp (G (n + 1)) * γ ^ (n + 1) := by
            rw [hstep, Real.exp_add, pow_succ]; ring
  intro n
  have hG : G n ≤ M / (1 - β) :=
    div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hβ n]) hden.le
  exact (huG n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hG) hM) (pow_nonneg hγ.le n))

end

end PC003844

#print axioms PC003844.abs_logResponse_le
#print axioms PC003844.exists_logResponse_contraction
#print axioms PC003844.sharp_decay_of_geometric_bound


namespace PC003844

open scoped ComplexOrder Kronecker

noncomputable section

section Swap

variable {ι : Type*} [DecidableEq ι]

/-- Swap of the two copies in a product basis. -/
def localSwap : Matrix (ι × ι) (ι × ι) ℂ :=
  fun a b => if a = b.swap then 1 else 0

theorem localSwap_conjTranspose : (localSwap : Matrix (ι × ι) (ι × ι) ℂ).conjTranspose =
    localSwap := by
  ext i j
  have heq : j = i.swap ↔ i = j.swap := ⟨fun h => by simpa using (congrArg Prod.swap h).symm,
    fun h => by simpa using (congrArg Prod.swap h).symm⟩
  by_cases h : i = j.swap <;> simp [Matrix.conjTranspose_apply, localSwap, heq, h]

variable [Fintype ι]

theorem localSwap_mul (M : Matrix (ι × ι) (ι × ι) ℂ) (i j : ι × ι) :
    ((localSwap : Matrix (ι × ι) (ι × ι) ℂ) * M) i j = M i.swap j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i.swap]
  · simp [localSwap]
  · intro k _ hk
    have hne : i ≠ k.swap := fun h => hk (by simpa using (congrArg Prod.swap h).symm)
    simp [localSwap, hne]
  · simp

theorem mul_localSwap (M : Matrix (ι × ι) (ι × ι) ℂ) (i j : ι × ι) :
    (M * (localSwap : Matrix (ι × ι) (ι × ι) ℂ)) i j = M i j.swap := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single j.swap]
  · simp [localSwap]
  · intro k _ hk
    simp [localSwap, hk]
  · simp

theorem localSwap_sq : (localSwap : Matrix (ι × ι) (ι × ι) ℂ) * localSwap = 1 := by
  ext i j
  rw [localSwap_mul]
  have heq : i.swap = j.swap ↔ i = j := ⟨fun h => by simpa using congrArg Prod.swap h,
    fun h => congrArg Prod.swap h⟩
  simp [localSwap, heq, Matrix.one_apply]

/-- The projection onto one swap eigenspace. -/
def swapSector (b : Bool) : Matrix (ι × ι) (ι × ι) ℂ :=
  (1 / 2 : ℂ) • (1 + (if b then (1 : ℂ) else -1) • localSwap)

theorem swapSector_sq (b : Bool) :
    (swapSector b : Matrix (ι × ι) (ι × ι) ℂ) * swapSector b = swapSector b := by
  unfold swapSector
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    smul_smul, localSwap_sq]
  cases b <;> simp <;> module

omit [Fintype ι] in
theorem swapSector_conjTranspose (b : Bool) :
    (swapSector b : Matrix (ι × ι) (ι × ι) ℂ).conjTranspose = swapSector b := by
  cases b <;> simp [swapSector, Matrix.conjTranspose_smul, localSwap_conjTranspose]

theorem swapSector_posSemidef (b : Bool) :
    (swapSector b : Matrix (ι × ι) (ι × ι) ℂ).PosSemidef := by
  simpa only [swapSector_conjTranspose, swapSector_sq] using
    Matrix.posSemidef_conjTranspose_mul_self (swapSector b : Matrix (ι × ι) (ι × ι) ℂ)

omit [Fintype ι] in
theorem swapSector_add : (swapSector true : Matrix (ι × ι) (ι × ι) ℂ) + swapSector false = 1 := by
  simp [swapSector]
  module

theorem swapSector_orthogonal :
    (swapSector true : Matrix (ι × ι) (ι × ι) ℂ) * swapSector false = 0 := by
  simp only [swapSector, ite_true, Bool.false_eq_true, ite_false, Matrix.smul_mul,
    Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_smul, localSwap_sq]
  module

theorem localSwap_trace :
    (localSwap : Matrix (ι × ι) (ι × ι) ℂ).trace = (Fintype.card ι : ℂ) := by
  classical
  have hcond (i j : ι) : (i, j) = (j, i) ↔ i = j :=
    ⟨fun h => congrArg Prod.fst h, fun h => by subst j; rfl⟩
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp [localSwap, hcond]

theorem swapSector_trace (b : Bool) :
    (swapSector b : Matrix (ι × ι) (ι × ι) ℂ).trace =
      (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + if b then 1 else -1) / 2 := by
  rw [swapSector, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    localSwap_trace, Fintype.card_prod]
  push_cast
  ring

end Swap

variable {ι α : Type*} [Fintype α]

def weightedBlocks (P : α → Matrix ι ι ℂ) (w : α → ℝ) : Matrix ι ι ℂ :=
  ∑ i : α, w i • P i

private theorem weightedBlocks_psd (P : α → Matrix ι ι ℂ) (hP : ∀ i, (P i).PosSemidef)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) : (weightedBlocks P w).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun i _ => (hP i).smul (hw i))

private theorem weightedBlocks_sub (P : α → Matrix ι ι ℂ) (u v : α → ℝ) :
    weightedBlocks P u - weightedBlocks P v = weightedBlocks P (fun i => u i - v i) := by
  simp [weightedBlocks, Finset.sum_sub_distrib, sub_smul]

private theorem weightedBlocks_smul (P : α → Matrix ι ι ℂ) (w : α → ℝ) (c : ℝ) :
    c • weightedBlocks P w = weightedBlocks P (fun i => c * w i) := by
  simp [weightedBlocks, Finset.smul_sum, smul_smul]

/-- Pointwise relative control of Choi block weights gives both matrix inequalities. -/
theorem relative_weightedBlocks (P : α → Matrix ι ι ℂ) (hP : ∀ i, (P i).PosSemidef)
    (measured ideal : α → ℝ) (δ : ℝ)
    (h : ∀ i, |measured i - ideal i| ≤ δ * ideal i) :
    (weightedBlocks P measured - (1 - δ) • weightedBlocks P ideal).PosSemidef ∧
    ((1 + δ) • weightedBlocks P ideal - weightedBlocks P measured).PosSemidef := by
  simp only [weightedBlocks_smul, weightedBlocks_sub]
  constructor
  · exact weightedBlocks_psd P hP _ fun i => by linarith [(abs_le.mp (h i)).1]
  · exact weightedBlocks_psd P hP _ fun i => by linarith [(abs_le.mp (h i)).2]

end

end PC003844

#print axioms PC003844.swapSector_posSemidef
#print axioms PC003844.swapSector_orthogonal
#print axioms PC003844.swapSector_trace
#print axioms PC003844.relative_weightedBlocks


namespace PC003844

open scoped Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairCount (a : ι) (x : ι × ι) : ℕ :=
  (if x.1 = a then 1 else 0) + (if x.2 = a then 1 else 0)

omit [Fintype ι] in
theorem pairCount_ext {x y : ι × ι}
    (h : ∀ a, pairCount a x = pairCount a y) : x = y ∨ x = y.swap := by
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  by_cases hik : i = k
  · subst k
    left
    congr 1
    by_contra hne
    have hh := h j
    have hrev : l ≠ j := fun e => hne e.symm
    simp [pairCount, hrev] at hh
  · by_cases hil : i = l
    · subst l
      right
      congr 1
      by_contra hne
      have hh := h j
      have hrev : k ≠ j := fun e => hne e.symm
      simp [pairCount, hrev] at hh
    · exfalso
      have hh := h i
      have hki : k ≠ i := fun e => hik e.symm
      have hli : l ≠ i := fun e => hil e.symm
      simp [pairCount, hki, hli] at hh

private def phaseAt (a x : ι) : ℂ := if x = a then Complex.I else 1

private theorem phaseDiagonal_unitary (a : ι) :
    Matrix.diagonal (phaseAt a) ∈ Matrix.unitaryGroup ι ℂ := by
  have hd : (Matrix.diagonal (phaseAt a)).conjTranspose =
      Matrix.diagonal (fun i => star (phaseAt a i)) := by
    ext x y
    by_cases h : x = y
    · subst y
      simp
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    hd, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hx : x = a <;> simp [phaseAt, hx, Complex.I_mul_I]
  · simp [h]

omit [Fintype ι] in
private theorem phasePair (a : ι) (x : ι × ι) :
    phaseAt a x.1 * phaseAt a x.2 = Complex.I ^ pairCount a x := by
  by_cases h₁ : x.1 = a <;> by_cases h₂ : x.2 = a <;>
    simp [phaseAt, pairCount, h₁, h₂, pow_two]

private theorem phaseCount_inj {p q : ℕ} (hp : p ≤ 2) (hq : q ≤ 2)
    (h : Complex.I ^ p = Complex.I ^ q) : p = q := by
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl
  all_goals first
    | rfl
    | have hr := congrArg Complex.re h
      norm_num [pow_two, Complex.I_mul_I] at hr

/-- Diagonal unitary phases exclude every entry outside the two-copy permutation pattern. -/
theorem commuting_two_copy_support (M : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∀ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ →
      (U ⊗ₖ U) * M = M * (U ⊗ₖ U))
    (x y : ι × ι) (hxy : x ≠ y) (hxy' : x ≠ y.swap) : M x y = 0 := by
  by_contra hn
  apply (pairCount_ext (x := x) (y := y) (by
    intro a
    have hEntry := congrArg (fun A : Matrix (ι × ι) (ι × ι) ℂ => A x y)
      (h (Matrix.diagonal (phaseAt a)) (phaseDiagonal_unitary a))
    simp only [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hEntry
    change (phaseAt a x.1 * phaseAt a x.2) * M x y =
      M x y * (phaseAt a y.1 * phaseAt a y.2) at hEntry
    rw [phasePair, phasePair, mul_comm (M x y)] at hEntry
    have hle (z : ι × ι) : pairCount a z ≤ 2 := by
      unfold pairCount
      split <;> split <;> omega
    exact phaseCount_inj (hle x) (hle y) (mul_right_cancel₀ hn hEntry))).elim hxy hxy'

omit [Fintype ι] in
private theorem perm_pair {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ p : Equiv.Perm ι, p i = k ∧ p j = l := by
  let e := Equiv.swap i k
  have hei : e i = k := Equiv.swap_apply_left i k
  have hej : k ≠ e j := by
    intro h
    exact hij (e.injective (hei.trans h))
  let f := Equiv.swap (e j) l
  refine ⟨e.trans f, ?_, Equiv.swap_apply_left (e j) l⟩
  change f (e i) = k
  rw [hei]
  exact Equiv.swap_apply_of_ne_of_ne hej hkl

private theorem permMatrix_unitary (p : Equiv.Perm ι) :
    p.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

omit [Fintype ι] in
private theorem permMatrix_twoCopy (p : Equiv.Perm ι) :
    p.permMatrix ℂ ⊗ₖ p.permMatrix ℂ =
      (p.prodCongr p).toPEquiv.toMatrix := by
  ext x y
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  by_cases h₁ : p i = k <;> by_cases h₂ : p j = l <;>
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.prodCongr_apply, h₁, h₂]

private theorem commuting_two_copy_relabel (M : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∀ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ →
      (U ⊗ₖ U) * M = M * (U ⊗ₖ U))
    (p : Equiv.Perm ι) (x y : ι × ι) :
    M (p.prodCongr p x) (p.prodCongr p y) = M x y := by
  have hcomm := h (p.permMatrix ℂ) (permMatrix_unitary p)
  rw [permMatrix_twoCopy] at hcomm
  change (p.prodCongr p).toPEquiv.toMatrix * M =
    M * (p.prodCongr p).toPEquiv.toMatrix at hcomm
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at hcomm
  have he := congrArg (fun A : Matrix (ι × ι) (ι × ι) ℂ => A x (p.prodCongr p y)) hcomm
  simpa only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] using he

/-- Permutation conjugacy makes each of the three allowed kinds of entry constant. -/
theorem commuting_two_copy_coefficients (M : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∀ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ →
      (U ⊗ₖ U) * M = M * (U ⊗ₖ U))
    {i j : ι} (hij : i ≠ j) :
    (∀ k, M (k, k) (k, k) = M (i, i) (i, i)) ∧
    (∀ k l, k ≠ l → M (k, l) (k, l) = M (i, j) (i, j)) ∧
    (∀ k l, k ≠ l → M (k, l) (l, k) = M (i, j) (j, i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simpa [Equiv.prodCongr_apply, Equiv.swap_apply_left] using
      commuting_two_copy_relabel M h (Equiv.swap i k) (i, i) (i, i)
  · intro k l hkl
    obtain ⟨p, hpi, hpj⟩ := perm_pair hij hkl
    simpa [Equiv.prodCongr_apply, hpi, hpj] using
      commuting_two_copy_relabel M h p (i, j) (i, j)
  · intro k l hkl
    obtain ⟨p, hpi, hpj⟩ := perm_pair hij hkl
    simpa [Equiv.prodCongr_apply, hpi, hpj] using
      commuting_two_copy_relabel M h p (i, j) (j, i)

private noncomputable def mixVector (i j : ι) : ι → ℂ :=
  Pi.single i 1 + Pi.single j 2

private noncomputable def twoSiteMix (i j : ι) : Matrix ι ι ℂ :=
  1 - (2 / 5 : ℂ) • Matrix.vecMulVec (mixVector i j) (mixVector i j)

private theorem twoSiteMix_mem_unitary {i j : ι} (hij : i ≠ j) :
    twoSiteMix i j ∈ Matrix.unitaryGroup ι ℂ := by
  let v := mixVector i j
  let H := Matrix.vecMulVec v v
  have hv : star v = v := by
    funext x
    by_cases hi : x = i <;> by_cases hj : x = j <;>
      simp [v, mixVector, Pi.star_apply, hi, hj, hij, Ne.symm hij]
  have hdot : v ⬝ᵥ v = 5 := by
    norm_num [v, mixVector, dotProduct_add, add_dotProduct, dotProduct_single,
      Pi.single_apply, hij, Ne.symm hij]
  have hH : H.conjTranspose = H := by
    simp [H, Matrix.conjTranspose_vecMulVec, hv]
  have hH₂ : H * H = (5 : ℂ) • H := by
    dsimp [H]
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot]
    ext a b
    simp [Matrix.vecMulVec_apply, mul_left_comm]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  change (1 - (2 / 5 : ℂ) • H) * (1 - (2 / 5 : ℂ) • H).conjTranspose = 1
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    star_div₀, star_ofNat, hH, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hH₂, smul_smul]
  module

omit [Fintype ι] in
private theorem twoSiteMix_diag {i j : ι} (hij : i ≠ j) :
    twoSiteMix i j i i = (3 / 5 : ℂ) := by
  norm_num [twoSiteMix, Matrix.vecMulVec_apply, mixVector, Pi.single_apply, hij]

omit [Fintype ι] in
private theorem twoSiteMix_offDiag {i j : ι} (hij : i ≠ j) :
    twoSiteMix i j i j = (-4 / 5 : ℂ) := by
  norm_num [twoSiteMix, Matrix.vecMulVec_apply, mixVector, Pi.single_apply, Matrix.one_apply,
    hij, Ne.symm hij]

private theorem commuting_two_copy_first_coeff (M : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∀ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ →
      (U ⊗ₖ U) * M = M * (U ⊗ₖ U))
    {i j : ι} (hij : i ≠ j) :
    M (i, i) (i, i) = M (i, j) (i, j) + M (j, i) (i, j) := by
  let U := twoSiteMix i j
  let V := U ⊗ₖ U
  let a := U i i * U i j
  have ha : a ≠ 0 := by
    dsimp [a, U]
    rw [twoSiteMix_diag hij, twoSiteMix_offDiag hij]
    norm_num
  have hv₁ : V (i, i) (i, j) = a := rfl
  have hv₂ : V (i, i) (j, i) = a := mul_comm _ _
  have hleft : (V * M) (i, i) (i, j) =
      a * M (i, j) (i, j) + a * M (j, i) (i, j) := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ z ∈ ({(i, j), (j, i)} : Finset (ι × ι)), V (i, i) z * M z (i, j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rw [commuting_two_copy_support M h _ _ hz.1 hz.2, mul_zero]
      _ = _ := by
        have hne : (i, j) ≠ (j, i) := fun e => hij (congrArg Prod.fst e)
        simp [hne, hv₁, hv₂]
  have hright : (M * V) (i, i) (i, j) = M (i, i) (i, i) * a := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (i, i)]
    · rw [hv₁]
    · intro z _ hz
      rw [commuting_two_copy_support M h _ _ (fun e => hz e.symm)
        (fun e => hz (by simpa using (congrArg Prod.swap e).symm)), zero_mul]
    · simp
  have he := congrArg (fun A : Matrix (ι × ι) (ι × ι) ℂ => A (i, i) (i, j))
    (h U (twoSiteMix_mem_unitary hij))
  change (V * M) (i, i) (i, j) = (M * V) (i, i) (i, j) at he
  rw [hleft, hright] at he
  apply mul_left_cancel₀ ha
  rw [mul_add, he, mul_comm]

/-- The commutant of the two-copy unitary action consists of the identity and swap. -/
theorem commuting_two_copy_eq {i j : ι} (hij : i ≠ j) (M : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∀ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ →
      (U ⊗ₖ U) * M = M * (U ⊗ₖ U)) :
    ∃ b c : ℂ, ∀ x y, M x y = (if x = y then b else 0) + (if x = y.swap then c else 0) := by
  let b := M (i, j) (i, j)
  let c := M (i, j) (j, i)
  obtain ⟨hd, hb, hc⟩ := commuting_two_copy_coefficients M h hij
  have hdiag : M (i, i) (i, i) = b + c := by
    rw [commuting_two_copy_first_coeff M h hij, hc j i (Ne.symm hij)]
  refine ⟨b, c, ?_⟩
  rintro ⟨x, z⟩ y
  by_cases hxy : (x, z) = y
  · subst y
    by_cases hxz : x = z
    · subst z
      simpa using (hd x).trans hdiag
    · simpa [hxz, b] using hb x z hxz
  · by_cases hswap : (x, z) = y.swap
    · have hy : y = (z, x) := by simpa using (congrArg Prod.swap hswap).symm
      subst y
      have hxz : x ≠ z := fun e => hxy (by subst z; rfl)
      simpa [hxz, c] using hc x z hxz
    · simpa [hxy, hswap] using commuting_two_copy_support M h _ _ hxy hswap

end PC003844

#print axioms PC003844.commuting_two_copy_support
#print axioms PC003844.commuting_two_copy_coefficients
#print axioms PC003844.commuting_two_copy_eq

/- This fragment is checked in CoreBuild after the registered Haar definitions. -/
namespace PC003844

open MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev PairMatrix (ι : Type*) := Matrix (ι × ι) (ι × ι) ℂ

def twoCopyLift (U : Matrix ι ι ℂ) : PairMatrix ι := U ⊗ₖ U

omit [DecidableEq ι] in
private theorem twoCopyLift_mul (U V : Matrix ι ι ℂ) :
    twoCopyLift (U * V) = twoCopyLift U * twoCopyLift V := by
  simpa only [twoCopyLift] using (Matrix.mul_kronecker_mul U V U V)

omit [Fintype ι] [DecidableEq ι] in
private theorem twoCopyLift_conjTranspose (U : Matrix ι ι ℂ) :
    twoCopyLift U.conjTranspose = (twoCopyLift U).conjTranspose := by
  simp [twoCopyLift, Matrix.conjTranspose_kronecker]

private theorem twoCopyLift_unitary (U : UnitaryOn ι) :
    twoCopyLift U.val ∈ Matrix.unitaryGroup (ι × ι) ℂ := by
  have hU := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    ← twoCopyLift_conjTranspose, ← twoCopyLift_mul, ← Matrix.star_eq_conjTranspose,
    hU]
  simp [twoCopyLift]

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_twoCopyLift : Continuous (twoCopyLift (ι := ι)) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun U : Matrix ι ι ℂ => U i.1 j.1 * U i.2 j.2)
  fun_prop

def twoCopyConjugation (X : PairMatrix ι) (U : UnitaryOn ι) : PairMatrix ι :=
  twoCopyLift U.val * X * (twoCopyLift U.val).conjTranspose

private theorem integrable_twoCopyConjugation (X : PairMatrix ι) :
    Integrable (twoCopyConjugation X) (unitaryHaar ι) := by
  have hl : Continuous (fun U : UnitaryOn ι => twoCopyLift U.val) :=
    continuous_twoCopyLift.comp continuous_subtype_val
  have h : Continuous (twoCopyConjugation X) := by
    unfold twoCopyConjugation
    fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def haarTwoCopyTwirl (X : PairMatrix ι) : PairMatrix ι :=
  ∫ U : UnitaryOn ι, twoCopyConjugation X U ∂unitaryHaar ι

/-- Haar twirling is invariant under the conjugation action of every two-copy unitary. -/
theorem conjugate_haarTwoCopyTwirl (X : PairMatrix ι) (A : UnitaryOn ι) :
    twoCopyLift A.val * haarTwoCopyTwirl X * (twoCopyLift A.val).conjTranspose =
      haarTwoCopyTwirl X := by
  let B := twoCopyLift A.val
  let C₀ : PairMatrix ι →ₗ[ℂ] PairMatrix ι :=
    { toFun := fun Y => B * Y * B.conjTranspose
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  let C := C₀.toContinuousLinearMap
  let : (unitaryHaar ι).IsMulLeftInvariant := by
    unfold unitaryHaar
    infer_instance
  change C (∫ U : UnitaryOn ι, twoCopyConjugation X U ∂unitaryHaar ι) = _
  rw [← C.integral_comp_comm (integrable_twoCopyConjugation X)]
  calc
    _ = ∫ U : UnitaryOn ι, twoCopyConjugation X (A * U) ∂unitaryHaar ι := by
      apply integral_congr_ae
      filter_upwards [] with U
      change B * (twoCopyLift U.val * X * (twoCopyLift U.val).conjTranspose) * B.conjTranspose =
        twoCopyLift (A.val * U.val) * X * (twoCopyLift (A.val * U.val)).conjTranspose
      rw [twoCopyLift_mul, Matrix.conjTranspose_mul]
      simp only [B, mul_assoc]
    _ = haarTwoCopyTwirl X := integral_mul_left_eq_self (twoCopyConjugation X) A

/-- The Haar twirl has only identity and swap coefficients. -/
theorem haarTwoCopyTwirl_span {i j : ι} (hij : i ≠ j) (X : PairMatrix ι) :
    ∃ b c : ℂ, ∀ x y,
      haarTwoCopyTwirl X x y = (if x = y then b else 0) + (if x = y.swap then c else 0) := by
  apply commuting_two_copy_eq hij (haarTwoCopyTwirl X)
  intro A hA
  let U : UnitaryOn ι := ⟨A, hA⟩
  have h := congrArg (fun M : PairMatrix ι => M * twoCopyLift A)
    (conjugate_haarTwoCopyTwirl X U)
  have hU := Matrix.mem_unitaryGroup_iff'.mp (twoCopyLift_unitary U)
  change twoCopyLift A * haarTwoCopyTwirl X = haarTwoCopyTwirl X * twoCopyLift A
  change (twoCopyLift A * haarTwoCopyTwirl X * (twoCopyLift A).conjTranspose) * twoCopyLift A =
    haarTwoCopyTwirl X * twoCopyLift A at h
  simpa only [mul_assoc, ← Matrix.star_eq_conjTranspose,
    show star (twoCopyLift A) * twoCopyLift A = 1 from hU, mul_one] using h

private theorem swap_commute_twoCopyLift (U : Matrix ι ι ℂ) :
    (localSwap : PairMatrix ι) * twoCopyLift U = twoCopyLift U * localSwap := by
  ext i j
  rw [localSwap_mul, mul_localSwap]
  exact mul_comm _ _

private theorem sector_commute_twoCopyLift (b : Bool) (U : Matrix ι ι ℂ) :
    (swapSector b : PairMatrix ι) * twoCopyLift U = twoCopyLift U * swapSector b := by
  simp only [swapSector, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, swap_commute_twoCopyLift]

theorem sector_trace_haarTwoCopyTwirl (b : Bool) (X : PairMatrix ι) :
    ((swapSector b : PairMatrix ι) * haarTwoCopyTwirl X).trace = (swapSector b * X).trace := by
  let P : PairMatrix ι := swapSector b
  let L₀ : PairMatrix ι →ₗ[ℂ] ℂ :=
    { toFun := fun Y => (P * Y).trace
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp }
  let L := L₀.toContinuousLinearMap
  change L (∫ U : UnitaryOn ι, twoCopyConjugation X U ∂unitaryHaar ι) = (P * X).trace
  rw [← L.integral_comp_comm (integrable_twoCopyConjugation X)]
  have h (U : UnitaryOn ι) : L (twoCopyConjugation X U) = (P * X).trace := by
    let W := twoCopyLift U.val
    have hu : W.conjTranspose * W = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (twoCopyLift_unitary U)
    have hc : P * W = W * P := sector_commute_twoCopyLift b U.val
    change (P * (W * X * W.conjTranspose)).trace = (P * X).trace
    calc
      _ = ((W * (P * X)) * W.conjTranspose).trace := by
        rw [← mul_assoc, ← mul_assoc P W X, hc, mul_assoc W P X]
      _ = ((W.conjTranspose * W) * (P * X)).trace := by
        rw [Matrix.trace_mul_comm (W * (P * X)) W.conjTranspose, ← mul_assoc]
      _ = _ := by rw [hu, one_mul]
  simp [h]

private theorem swapSector_orthogonal' :
    (swapSector false : PairMatrix ι) * swapSector true = 0 := by
  have h := congrArg Matrix.conjTranspose (swapSector_orthogonal (ι := ι))
  simpa only [Matrix.conjTranspose_mul, swapSector_conjTranspose, Matrix.conjTranspose_zero] using h

private theorem swapSector_trace_ne_zero [Nontrivial ι] (b : Bool) :
    (swapSector b : PairMatrix ι).trace ≠ 0 := by
  have hc : 1 < Fintype.card ι := Fintype.one_lt_card
  have h₀ : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  have hm : (Fintype.card ι : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc.ne')
  have hp : (Fintype.card ι : ℂ) + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    have hn : 0 ≤ (Fintype.card ι : ℝ) := by positivity
    linarith
  rw [swapSector_trace]
  cases b
  · simpa only [Bool.false_eq_true, ite_false, ← sub_eq_add_neg] using
      div_ne_zero (mul_ne_zero h₀ hm) two_ne_zero
  · simpa only [ite_true] using div_ne_zero (mul_ne_zero h₀ hp) two_ne_zero

/-- Full Haar twirling replaces each swap sector by its normalized projector. -/
theorem haarTwoCopyTwirl_formula (X : PairMatrix ι) {i j : ι} (hij : i ≠ j) :
    haarTwoCopyTwirl X =
      ((swapSector true * X).trace / (swapSector true : PairMatrix ι).trace) • swapSector true +
      ((swapSector false * X).trace / (swapSector false : PairMatrix ι).trace) • swapSector false := by
  let : Nontrivial ι := ⟨i, j, hij⟩
  obtain ⟨a, c, h⟩ := haarTwoCopyTwirl_span hij X
  have hx : haarTwoCopyTwirl X = a • (1 : PairMatrix ι) + c • localSwap := by
    ext x y
    rw [h x y]
    by_cases h₁ : x = y <;> by_cases h₂ : x = y.swap <;>
      simp [Matrix.one_apply, localSwap, h₁, h₂]
  have hsplit : haarTwoCopyTwirl X =
      (a + c) • swapSector true + (a - c) • swapSector false := by
    rw [hx]
    simp [swapSector]
    module
  have h₁ : (a + c) = (swapSector true * X).trace / (swapSector true : PairMatrix ι).trace := by
    apply (eq_div_iff (swapSector_trace_ne_zero true)).mpr
    have ht := sector_trace_haarTwoCopyTwirl true X
    rw [hsplit] at ht
    simpa only [Matrix.mul_add, Matrix.mul_smul, swapSector_sq, swapSector_orthogonal, smul_zero,
      add_zero, Matrix.trace_smul, smul_eq_mul] using ht
  have h₂ : (a - c) = (swapSector false * X).trace / (swapSector false : PairMatrix ι).trace := by
    apply (eq_div_iff (swapSector_trace_ne_zero false)).mpr
    have ht := sector_trace_haarTwoCopyTwirl false X
    rw [hsplit] at ht
    simpa only [Matrix.mul_add, Matrix.mul_smul, swapSector_sq, swapSector_orthogonal', smul_zero,
      zero_add, Matrix.trace_smul, smul_eq_mul] using ht
  rw [hsplit, h₁, h₂]

private theorem twoCopyConjugation_single (U : UnitaryOn ι) (a b i j : TwoCopies ι) :
    twoCopyConjugation (Matrix.single i j 1) U a b = twoCopyChoi U.val (a, i) (b, j) := by
  let V := twoCopyLift U.val
  change (V * (Matrix.single i j 1 : PairMatrix ι) * V.conjTranspose) a b =
    V a i * star (V b j)
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Matrix.conjTranspose_apply]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
  · simp

private theorem haarTwoCopyTwirl_single_entry (a b i j : TwoCopies ι) :
    (∫ U : UnitaryOn ι, twoCopyChoi U.val (a, i) (b, j) ∂unitaryHaar ι) =
      haarTwoCopyTwirl (Matrix.single i j 1) a b := by
  let L₀ : PairMatrix ι →ₗ[ℂ] ℂ :=
    { toFun := fun Y => Y a b
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L := L₀.toContinuousLinearMap
  change _ = L (∫ U : UnitaryOn ι, twoCopyConjugation (Matrix.single i j 1) U ∂unitaryHaar ι)
  rw [← L.integral_comp_comm (integrable_twoCopyConjugation _)]
  apply integral_congr_ae
  filter_upwards [] with U
  exact (twoCopyConjugation_single U a b i j).symm

/-- The two blocks of the original problem's Haar Choi matrix. -/
theorem registered_haarChoi_formula (n q : ℕ) {i j : BasisWord n q} (hij : i ≠ j) :
    haarChoi n q =
      ((swapSector true : PairMatrix (BasisWord n q)).trace)⁻¹ •
        (swapSector true ⊗ₖ (swapSector true).transpose) +
      ((swapSector false : PairMatrix (BasisWord n q)).trace)⁻¹ •
        (swapSector false ⊗ₖ (swapSector false).transpose) := by
  ext x y
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  change (∫ U : UnitaryOn (BasisWord n q), twoCopyChoi U.val (a, b) (c, d)
    ∂unitaryHaar (BasisWord n q)) = _
  rw [haarTwoCopyTwirl_single_entry, haarTwoCopyTwirl_formula _ hij]
  simp [Matrix.trace_mul_single, Matrix.transpose_apply,
    div_eq_mul_inv, mul_left_comm, mul_comm]

/-- The registered collision moment is the all-zero diagonal entry of the circuit Choi matrix. -/
theorem registered_collision_eq_choi (n q t : ℕ) (hq : 0 < q) :
    let z := zeroWord n q hq
    collisionMoment n q t hq = (brickworkChoi n q t ((z, z), (z, z)) ((z, z), (z, z))).re := by
  dsimp only
  let z := zeroWord n q hq
  let a : ChoiIndex (BasisWord n q) := ((z, z), (z, z))
  change (∫ g : GateSample n q t, ‖circuit g z z‖ ^ 4 ∂gateMeasure n q t) =
    (∫ g : GateSample n q t, twoCopyChoi (circuit g) a a ∂gateMeasure n q t).re
  have hre :
      (∫ g : GateSample n q t, (twoCopyChoi (circuit g) a a).re ∂gateMeasure n q t) =
        (∫ g : GateSample n q t, twoCopyChoi (circuit g) a a ∂gateMeasure n q t).re :=
    integral_re (integrable_brickworkChoi_entry n q t a a)
  rw [← hre]
  apply integral_congr_ae
  filter_upwards [] with g
  have h (u : ℂ) : ‖u‖ ^ 4 = ((u * u) * starRingEnd ℂ (u * u)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, norm_mul]
    ring
  exact h (circuit g z z)

end

end PC003844

#print axioms PC003844.conjugate_haarTwoCopyTwirl
#print axioms PC003844.haarTwoCopyTwirl_span
#print axioms PC003844.haarTwoCopyTwirl_formula
#print axioms PC003844.registered_haarChoi_formula
#print axioms PC003844.registered_collision_eq_choi

/- This fragment uses the registered definitions of bonds, gates, and layer matrices. -/
namespace PC003844

noncomputable section

/-- A gate endpoint is specified by the bond and a bit for its right endpoint. -/
def bondEndpoint {n s : ℕ} (p : Bond n s × Bool) : Fin n :=
  if p.2 then rightSite p.1 else p.1.val

@[simp] theorem bondEndpoint_left {n s : ℕ} (b : Bond n s) :
    bondEndpoint (b, false) = b.val := rfl

@[simp] theorem bondEndpoint_right {n s : ℕ} (b : Bond n s) :
    bondEndpoint (b, true) = rightSite b := rfl

theorem bondEndpoint_injective (n s : ℕ) :
    Function.Injective (bondEndpoint (n := n) (s := s)) := by
  rintro ⟨b, x⟩ ⟨c, y⟩ h
  have hb := b.property.2
  have hc := c.property.2
  have hl := congrArg Fin.val h
  cases x <;> cases y
  · have hbc : b = c := Subtype.ext (Fin.ext (by simpa using hl))
    rw [hbc]
  · simp [rightSite] at hl
    omega
  · simp [rightSite] at hl
    omega
  · have hbc : b = c := Subtype.ext (Fin.ext (by
      simp [rightSite] at hl
      omega))
    rw [hbc]

abbrev IdleSite (n s : ℕ) :=
  {i : Fin n // i ∉ Set.range (bondEndpoint (n := n) (s := s))}

theorem mem_idle_iff {n s : ℕ} (i : Fin n) :
    i ∉ Set.range (bondEndpoint (n := n) (s := s)) ↔
      ∀ b : Bond n s, i ≠ b.val ∧ i ≠ rightSite b := by
  constructor
  · intro h b
    exact ⟨fun hn => h ⟨(b, false), hn.symm⟩, fun hn => h ⟨(b, true), hn.symm⟩⟩
  · intro h
    rintro ⟨⟨b, side⟩, hb⟩
    cases side
    · exact (h b).1 hb.symm
    · exact (h b).2 hb.symm

/-- For an even open chain the first matching covers the entire chain. -/
theorem firstLayer_idle_empty (n : ℕ) (hn : Even n) : IsEmpty (IdleSite n 0) := by
  refine ⟨fun i => i.property ?_⟩
  have hi := i.val.isLt
  obtain ⟨k, hk⟩ := hn
  by_cases hleft : i.val.val % 2 = 0
  · let b : Bond n 0 := ⟨i.val, by omega, hleft⟩
    exact ⟨(b, false), rfl⟩
  · let b : Bond n 0 := ⟨⟨i.val.val - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    exact ⟨(b, true), Fin.ext (by change i.val.val - 1 + 1 = i.val.val; omega)⟩

private theorem bondOrIdle_bijective (n s : ℕ) :
    Function.Bijective (Sum.elim bondEndpoint Subtype.val :
      (Bond n s × Bool) ⊕ IdleSite n s → Fin n) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl ((bondEndpoint_injective n s) h)
        | inr y => exact (y.property ⟨x, h⟩).elim
    | inr x =>
        cases y with
        | inl y => exact (x.property ⟨y, h.symm⟩).elim
        | inr y => exact congrArg Sum.inr (Subtype.ext h)
  · intro i
    by_cases hi : i ∈ Set.range (bondEndpoint (n := n) (s := s))
    · obtain ⟨x, hx⟩ := hi
      exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩

/-- The sites of one matching are its disjoint endpoints and its untouched sites. -/
def bondOrIdle (n s : ℕ) : (Bond n s × Bool) ⊕ IdleSite n s ≃ Fin n :=
  Equiv.ofBijective (Sum.elim bondEndpoint Subtype.val) (bondOrIdle_bijective n s)

@[simp] theorem bondOrIdle_inl {n s : ℕ} (p : Bond n s × Bool) :
    bondOrIdle n s (Sum.inl p) = bondEndpoint p := rfl

@[simp] theorem bondOrIdle_inr {n s : ℕ} (i : IdleSite n s) :
    bondOrIdle n s (Sum.inr i) = i.val := rfl

private def readLayerSite {n s : ℕ} {A : Type}
    (y : (Bond n s → A × A) × (IdleSite n s → A)) :
    (Bond n s × Bool) ⊕ IdleSite n s → A
  | Sum.inl (b, false) => (y.1 b).1
  | Sum.inl (b, true) => (y.1 b).2
  | Sum.inr j => y.2 j

/-- Split a site-indexed family into its values on occupied bonds and idle sites. -/
def layerSiteEquiv (n s : ℕ) (A : Type) :
    (Fin n → A) ≃ (Bond n s → A × A) × (IdleSite n s → A) where
  toFun x := (fun b => (x b.val, x (rightSite b)), fun i => x i.val)
  invFun y := fun i => readLayerSite y ((bondOrIdle n s).symm i)
  left_inv x := by
    funext i
    obtain ⟨o, rfl⟩ := (bondOrIdle n s).surjective i
    change readLayerSite (fun b => (x b.val, x (rightSite b)), fun j => x j.val)
      ((bondOrIdle n s).symm (bondOrIdle n s o)) = x (bondOrIdle n s o)
    rw [Equiv.symm_apply_apply]
    cases o with
    | inl o =>
        obtain ⟨b, side⟩ := o
        cases side <;> rfl
    | inr i => rfl
  right_inv y := by
    apply Prod.ext
    · funext b
      have hl : b.val = bondOrIdle n s (Sum.inl (b, false)) := rfl
      have hr : rightSite b = bondOrIdle n s (Sum.inl (b, true)) := rfl
      change (readLayerSite y ((bondOrIdle n s).symm b.val),
        readLayerSite y ((bondOrIdle n s).symm (rightSite b))) = y.1 b
      rw [hl, hr, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    · funext i
      have hi : i.val = bondOrIdle n s (Sum.inr i) := rfl
      change readLayerSite y ((bondOrIdle n s).symm i.val) = y.2 i
      rw [hi, Equiv.symm_apply_apply]
      rfl

/-- A basis word consists of its two-site words on occupied bonds and the idle word. -/
abbrev layerWordEquiv (n q s : ℕ) := layerSiteEquiv n s (Fin q)

theorem idleWord_eq_iff {n q s : ℕ} (x y : BasisWord n q) :
    (layerWordEquiv n q s x).2 = (layerWordEquiv n q s y).2 ↔
      ∀ i : Fin n, (∀ b : Bond n s, i ≠ b.val ∧ i ≠ rightSite b) → x i = y i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, (mem_idle_iff i).2 hi⟩
  · intro h
    funext i
    exact h i.val ((mem_idle_iff i.val).1 i.property)

/-- The registered layer entries after splitting a basis word into its sites. -/
theorem layerMatrix_eq_bond_product {n q t : ℕ} (g : GateSample n q t) (s : Fin t)
    (x y : BasisWord n q) :
    layerMatrix g s x y =
      if (layerWordEquiv n q s.val x).2 = (layerWordEquiv n q s.val y).2 then
        ∏ b : Bond n s.val,
          (g ⟨s, b⟩).val ((layerWordEquiv n q s.val x).1 b) ((layerWordEquiv n q s.val y).1 b)
      else 0 := by
  classical
  by_cases h : (layerWordEquiv n q s.val x).2 = (layerWordEquiv n q s.val y).2
  · have hs := (idleWord_eq_iff x y).mp h
    unfold layerMatrix
    rw [ite_eq_left hs, ite_eq_left h]
    rfl
  · have hs := mt (idleWord_eq_iff x y).mpr h
    unfold layerMatrix
    rw [ite_eq_right hs, ite_eq_right h]

end

end PC003844

#print axioms PC003844.bondEndpoint_injective
#print axioms PC003844.firstLayer_idle_empty
#print axioms PC003844.layerWordEquiv
#print axioms PC003844.layerMatrix_eq_bond_product

/- One layer of the registered brickwork circuit averages independently over its gates. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical Kronecker
open MeasureTheory

def layerIdleCopies {n q s : ℕ} (a : TwoCopies (BasisWord n q)) :
    TwoCopies (IdleSite n s → Fin q) :=
  ((layerWordEquiv n q s a.1).2, (layerWordEquiv n q s a.2).2)

def layerBondCopies {n q s : ℕ} (b : Bond n s) (a : TwoCopies (BasisWord n q)) :
    TwoCopies (Fin q × Fin q) :=
  ((layerWordEquiv n q s a.1).1 b, (layerWordEquiv n q s a.2).1 b)

def layerBondChoiIndex {n q s : ℕ} (b : Bond n s) (a : ChoiIndex (BasisWord n q)) :
    ChoiIndex (Fin q × Fin q) :=
  (layerBondCopies b a.1, layerBondCopies b a.2)

private theorem twoCopyChoi_layerMatrix {n q t : ℕ} (g : GateSample n q t) (s : Fin t)
    (a b : ChoiIndex (BasisWord n q)) :
    twoCopyChoi (layerMatrix g s) a b =
      if layerIdleCopies (s := s.val) a.1 = layerIdleCopies a.2 ∧
          layerIdleCopies (s := s.val) b.1 = layerIdleCopies b.2 then
        ∏ e : Bond n s.val, twoCopyChoi (g ⟨s, e⟩).val
          (layerBondChoiIndex e a) (layerBondChoiIndex e b)
      else 0 := by
  classical
  simp only [twoCopyChoi, Matrix.kroneckerMap_apply, layerMatrix_eq_bond_product,
    layerIdleCopies, Prod.mk.injEq, layerBondChoiIndex, layerBondCopies]
  split_ifs <;> simp_all only [mul_zero, zero_mul, star_zero, star_prod, star_mul',
    ← Finset.prod_mul_distrib, and_true, and_false, not_true_eq_false]

private def padLayerFunctions {n q t : ℕ} {s : Fin t}
    (F : Bond n s.val → UnitaryOn (Fin q × Fin q) → ℂ)
    (e : GateSlot n t) (U : UnitaryOn (Fin q × Fin q)) : ℂ :=
  if h : e.1 = s then F (h ▸ e.2) U else 1

private theorem prod_padLayerFunctions {n q t : ℕ} {s : Fin t}
    (F : Bond n s.val → UnitaryOn (Fin q × Fin q) → ℂ) (g : GateSample n q t) :
    (∏ e : GateSlot n t, padLayerFunctions F e (g e)) =
      ∏ e : Bond n s.val, F e (g ⟨s, e⟩) := by
  classical
  rw [Fintype.prod_sigma]
  rw [Finset.prod_eq_single s]
  · simp [padLayerFunctions]
  · intro a _ ha
    simp [padLayerFunctions, ha]
  · simp

private theorem integral_prod_bond {n q t : ℕ} (s : Fin t)
    (F : Bond n s.val → UnitaryOn (Fin q × Fin q) → ℂ) :
    (∫ g : GateSample n q t, ∏ e : Bond n s.val, F e (g ⟨s, e⟩) ∂gateMeasure n q t) =
      ∏ e : Bond n s.val, ∫ U, F e U ∂unitaryHaar (Fin q × Fin q) := by
  classical
  simp_rw [← prod_padLayerFunctions F]
  unfold gateMeasure
  rw [integral_fintype_prod_eq_prod, Fintype.prod_sigma, Finset.prod_eq_single s]
  · simp [padLayerFunctions]
  · intro a _ ha
    simp [padLayerFunctions, ha]
  · simp

/-- Entry of the averaged layer in the same Choi order as the registered circuit. -/
def layerChoi {n q t : ℕ} (s : Fin t) : ChoiMatrix (BasisWord n q) :=
  fun a b => ∫ g : GateSample n q t, twoCopyChoi (layerMatrix g s) a b ∂gateMeasure n q t

theorem layerChoi_eq_bond_haar {n q t : ℕ} (s : Fin t)
    (a b : ChoiIndex (BasisWord n q)) :
    layerChoi (n := n) (q := q) s a b =
      if layerIdleCopies (s := s.val) a.1 = layerIdleCopies a.2 ∧
          layerIdleCopies (s := s.val) b.1 = layerIdleCopies b.2 then
        ∏ e : Bond n s.val, ∫ U : UnitaryOn (Fin q × Fin q),
          twoCopyChoi U.val (layerBondChoiIndex e a) (layerBondChoiIndex e b)
            ∂unitaryHaar (Fin q × Fin q)
      else 0 := by
  classical
  simp only [layerChoi, twoCopyChoi_layerMatrix]
  split_ifs
  · exact integral_prod_bond s
      (fun e U => twoCopyChoi U.val (layerBondChoiIndex e a) (layerBondChoiIndex e b))
  · simp

end

end PC003844

#print axioms PC003844.layerChoi_eq_bond_haar

/- Composition and independent coordinates for the registered circuit. -/
namespace PC003844

noncomputable section

open MeasureTheory
open scoped BigOperators Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entries of a two-copy channel as a matrix on pairs of basis indices. -/
def twoCopyLiouville (A : Matrix ι ι ℂ) : Matrix (ChoiIndex ι) (ChoiIndex ι) ℂ :=
  twoCopyLift A ⊗ₖ (twoCopyLift A).map (starRingEnd ℂ)

omit [Fintype ι] [DecidableEq ι] in
theorem twoCopyLiouville_entry (A : Matrix ι ι ℂ) (a b i j : TwoCopies ι) :
    twoCopyLiouville A (a, b) (i, j) = twoCopyChoi A (a, i) (b, j) := rfl

omit [Fintype ι] in
theorem twoCopyLiouville_one : twoCopyLiouville (1 : Matrix ι ι ℂ) = 1 := by
  simp [twoCopyLiouville, twoCopyLift, Matrix.map_one]

omit [DecidableEq ι] in
theorem twoCopyLiouville_mul (A B : Matrix ι ι ℂ) :
    twoCopyLiouville (A * B) = twoCopyLiouville A * twoCopyLiouville B := by
  simp only [twoCopyLiouville, twoCopyLift_mul, Matrix.map_mul, Matrix.mul_kronecker_mul]

omit [DecidableEq ι] in
private theorem twoCopyLiouville_fold {α : Type} (A : α → Matrix ι ι ℂ)
    (layers : List α) (initial : Matrix ι ι ℂ) :
    twoCopyLiouville (layers.foldl (fun acc s => A s * acc) initial) =
      layers.foldl (fun acc s => twoCopyLiouville (A s) * acc) (twoCopyLiouville initial) := by
  induction layers generalizing initial with
  | nil => rfl
  | cons s layers ih =>
    simp only [List.foldl_cons, ih, twoCopyLiouville_mul]

theorem twoCopyLiouville_circuit {n q t : ℕ} (g : GateSample n q t) :
    twoCopyLiouville (circuit g) =
      (List.finRange t).foldl (fun acc s => twoCopyLiouville (layerMatrix g s) * acc) 1 := by
  simp only [circuit, twoCopyLiouville_fold, twoCopyLiouville_one]

abbrev LayerGates (n q s : ℕ) := Bond n s → UnitaryOn (Fin q × Fin q)

def layerGateMeasure (n q s : ℕ) : Measure (LayerGates n q s) :=
  Measure.pi (fun _ : Bond n s => unitaryHaar (Fin q × Fin q))

instance layerGateMeasure_isProbability (n q s : ℕ) :
    IsProbabilityMeasure (layerGateMeasure n q s) := by
  unfold layerGateMeasure
  infer_instance

abbrev LayerSamples (n q t : ℕ) := (s : Fin t) → LayerGates n q s.val

def layerSamplesMeasure (n q t : ℕ) : Measure (LayerSamples n q t) :=
  Measure.pi fun s : Fin t => layerGateMeasure n q s.val

/-- Regrouping the gate slots by layer gives a product of layer gate measures. -/
def layerSamplesEquiv (n q t : ℕ) : GateSample n q t ≃ᵐ LayerSamples n q t where
  toEquiv := Equiv.piCurry (fun _ _ => UnitaryOn (Fin q × Fin q))
  measurable_toFun := Measurable.of_eval fun s =>
    Measurable.of_eval fun b => measurable_pi_apply (⟨s, b⟩ : GateSlot n t)
  measurable_invFun := Measurable.of_eval fun e =>
    (measurable_pi_apply e.2).comp (measurable_pi_apply e.1)

@[simp] theorem layerSamplesEquiv_symm_apply {n q t : ℕ}
    (g : LayerSamples n q t) (e : GateSlot n t) :
    (layerSamplesEquiv n q t).symm g e = g e.1 e.2 := by
  cases e
  rfl

theorem layerSamplesEquiv_preserving (n q t : ℕ) :
    MeasurePreserving (layerSamplesEquiv n q t).symm (layerSamplesMeasure n q t)
      (gateMeasure n q t) := by
  let e := (layerSamplesEquiv n q t).symm
  refine ⟨e.measurable, ?_⟩
  unfold gateMeasure
  symm
  apply Measure.pi_eq
  intro rect hrect
  rw [e.map_apply]
  have hpre : e ⁻¹' (Set.pi Set.univ rect) =
      Set.pi Set.univ (fun s : Fin t => Set.pi Set.univ (fun b : Bond n s.val => rect ⟨s, b⟩)) := by
    ext g
    simp only [e, Set.mem_preimage, Set.mem_univ_pi, layerSamplesEquiv_symm_apply]
    exact ⟨fun h s b => h ⟨s, b⟩, fun h sb => h sb.1 sb.2⟩
  rw [hpre]
  simp only [layerSamplesMeasure, layerGateMeasure, Measure.pi_pi, Fintype.prod_sigma]

end

end PC003844

#print axioms PC003844.twoCopyLiouville_circuit
#print axioms PC003844.layerSamplesEquiv_preserving

/- Independent averaging commutes with the ordered product of the layer matrices. -/
namespace PC003844

noncomputable section

open MeasureTheory
open scoped BigOperators

/-- The earliest layer appears at the right of the matrix product. -/
def orderedLayerProduct {t : ℕ} {M : Type*} [Monoid M] (A : Fin t → M) : M :=
  (List.finRange t).foldl (fun acc s => A s * acc) 1

private theorem orderedLayerProduct_succ {t : ℕ} {M : Type*} [Monoid M]
    (A : Fin (t + 1) → M) :
    orderedLayerProduct A = orderedLayerProduct (fun s : Fin t => A s.succ) * A 0 := by
  have fold_mul {α : Type} (f : α → M) (xs : List α) (Y Z : M) :
      xs.foldl (fun acc s => f s * acc) (Y * Z) =
        xs.foldl (fun acc s => f s * acc) Y * Z := by
    induction xs generalizing Y with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons, ← mul_assoc, ih]
  simp only [orderedLayerProduct, List.finRange_succ, List.foldl_cons, mul_one, List.foldl_map]
  simpa only [one_mul] using fold_mul (fun s : Fin t => A s.succ) (List.finRange t) 1 (A 0)

private theorem continuous_orderedLayerProduct {t : ℕ} {X M : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [Monoid M] [ContinuousMul M]
    (A : Fin t → X → M) (hA : ∀ s, Continuous (A s)) :
    Continuous (fun x => orderedLayerProduct (fun s => A s x)) := by
  have hf (layers : List (Fin t)) (B : X → M) (hB : Continuous B) :
      Continuous (fun x => layers.foldl (fun acc s => A s x * acc) (B x)) := by
    induction layers generalizing B with
    | nil => exact hB
    | cons i layers ih => exact ih _ ((hA i).mul hB)
  exact hf _ _ continuous_const

theorem integral_orderedLayerProduct {t : ℕ} {E : Fin t → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, CompactSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)] {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : (i : Fin t) → E i → Matrix ι ι ℂ) (hA : ∀ i, Continuous (A i)) (a b : ι) :
    (∫ x : (i : Fin t) → E i, orderedLayerProduct (M := Matrix ι ι ℂ)
      (fun i => A i (x i)) a b ∂Measure.pi μ) =
      orderedLayerProduct (M := Matrix ι ι ℂ) (fun i c d => ∫ x, A i x c d ∂μ i) a b := by
  induction t generalizing a b with
  | zero =>
    simp [orderedLayerProduct, integral_const]
  | succ t ih =>
    let μ' (i : Fin t) := μ i.succ
    let B (x : (i : Fin t) → E i.succ) :=
      orderedLayerProduct (fun i => A i.succ (x i))
    have hB : Continuous B :=
      continuous_orderedLayerProduct (fun (i : Fin t) (x : (j : Fin t) → E j.succ) => A i.succ (x i))
        (fun i => (hA i.succ).comp (continuous_apply i))
    let e : ((i : Fin (t + 1)) → E i) ≃ᵐ (E 0 × ((i : Fin t) → E i.succ)) :=
      MeasurableEquiv.piFinSuccAbove E (0 : Fin (t + 1))
    have hp : MeasurePreserving e.symm ((μ 0).prod (Measure.pi μ')) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hp.integral_comp']
    have hentry (x : E 0 × ((i : Fin t) → E i.succ)) :
        orderedLayerProduct (fun i => A i (e.symm x i)) a b = (B x.2 * A 0 x.1) a b := by
      have hzero : e.symm x 0 = x.1 := congrArg Prod.fst (e.apply_symm_apply x)
      have hsucc (i : Fin t) : e.symm x i.succ = x.2 i :=
        congrArg (fun y => y.2 i) (e.apply_symm_apply x)
      simp only [orderedLayerProduct_succ, hzero, hsucc, B]
    simp_rw [hentry]
    have hproduct := congrArg (fun M : Matrix ι ι ℂ => M a b)
      (orderedLayerProduct_succ (M := Matrix ι ι ℂ) (fun i c d => ∫ x, A i x c d ∂μ i))
    erw [hproduct]
    simp only [Matrix.mul_apply]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∫ x : E 0 × ((i : Fin t) → E i.succ), A 0 x.1 k b * B x.2 a k
              ∂(μ 0).prod (Measure.pi μ') := by
          exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
        _ = (∫ x, A 0 x k b ∂μ 0) * (∫ y, B y a k ∂Measure.pi μ') :=
          integral_prod_mul (fun x => A 0 x k b) (fun y => B y a k)
        _ = (∫ y, B y a k ∂Measure.pi μ') * (∫ x, A 0 x k b ∂μ 0) := mul_comm _ _
        _ = _ := congrArg (fun v => v * ∫ x, A 0 x k b ∂μ 0)
          (ih μ' (fun i => A i.succ) (fun i => hA i.succ) a k)
    · intro k _
      have hc : Continuous fun x : E 0 × ((i : Fin t) → E i.succ) =>
          B x.2 a k * A 0 x.1 k b :=
        ((hB.matrix_elem a k).comp continuous_snd).mul
          (((hA 0).matrix_elem k b).comp continuous_fst)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end

end PC003844

#print axioms PC003844.integral_orderedLayerProduct

/- Averaging the original Choi matrix in the layer coordinates. -/
namespace PC003844

noncomputable section

open MeasureTheory
open scoped BigOperators Classical

def layerMatrixOn {n q s : ℕ} (g : LayerGates n q s) : CircuitMatrix n q :=
  fun x y =>
    if (layerWordEquiv n q s x).2 = (layerWordEquiv n q s y).2 then
      ∏ e : Bond n s, (g e).val ((layerWordEquiv n q s x).1 e) ((layerWordEquiv n q s y).1 e)
    else 0

theorem continuous_layerMatrixOn (n q s : ℕ) : Continuous (layerMatrixOn (n := n) (q := q) (s := s)) := by
  refine continuous_matrix fun x y => ?_
  by_cases h : (layerWordEquiv n q s x).2 = (layerWordEquiv n q s y).2
  · simp only [layerMatrixOn, ite_eq_left h]
    refine continuous_finsetProd _ fun b _ => ?_
    exact (continuous_subtype_val.comp (continuous_apply b)).matrix_elem _ _
  · simpa only [layerMatrixOn, ite_eq_right h] using
      (continuous_const : Continuous fun _ : LayerGates n q s => (0 : ℂ))

theorem layerMatrix_unflatten {n q t : ℕ} (g : LayerSamples n q t) (s : Fin t) :
    layerMatrix ((layerSamplesEquiv n q t).symm g) s = layerMatrixOn (g s) := by
  ext x y
  rw [layerMatrix_eq_bond_product]
  simp only [layerMatrixOn, layerSamplesEquiv_symm_apply]

private theorem integral_layer_sample {n q t : ℕ} (s : Fin t)
    (a b : ChoiIndex (BasisWord n q)) :
    (∫ g : LayerGates n q s.val, twoCopyChoi (layerMatrixOn g) a b
      ∂layerGateMeasure n q s.val) = layerChoi (n := n) (q := q) s a b := by
  let f : LayerGates n q s.val → ℂ := fun g => twoCopyChoi (layerMatrixOn g) a b
  have hf : Continuous f :=
    (continuous_twoCopyChoi_entry a b).comp (continuous_layerMatrixOn n q s.val)
  have h := measurePreserving_eval (fun i : Fin t => layerGateMeasure n q i.val) s
  have hm : Measure.map (fun z : LayerSamples n q t => z s) (layerSamplesMeasure n q t) =
    layerGateMeasure n q s.val := h.map_eq
  have hp := (layerSamplesEquiv_preserving n q t).integral_comp'
    (fun g => twoCopyChoi (layerMatrix g s) a b)
  calc
    _ = ∫ z : LayerSamples n q t, f (z s) ∂layerSamplesMeasure n q t := by
      rw [← hm]
      exact integral_map_of_stronglyMeasurable h.measurable hf.stronglyMeasurable
    _ = _ := by simpa only [layerChoi, layerMatrix_unflatten, f] using hp

/-- The original whole-circuit Choi entry is the ordered product of averaged layer channels. -/
theorem registered_brickworkChoi_layer_product {n q t : ℕ}
    (a b i j : TwoCopies (BasisWord n q)) :
    brickworkChoi n q t (a, i) (b, j) =
      orderedLayerProduct (M := ChoiMatrix (BasisWord n q))
        (fun s : Fin t => fun x y => layerChoi s (x.1, y.1) (x.2, y.2)) (a, b) (i, j) := by
  let A (s : Fin t) (g : LayerGates n q s.val) := twoCopyLiouville (layerMatrixOn g)
  have hA (s : Fin t) : Continuous (A s) := by
    refine continuous_matrix ?_
    rintro ⟨a, b⟩ ⟨i, j⟩
    exact (continuous_twoCopyChoi_entry (a, i) (b, j)).comp (continuous_layerMatrixOn n q s.val)
  change (∫ g, twoCopyLiouville (circuit g) (a, b) (i, j) ∂gateMeasure n q t) = _
  rw [← (layerSamplesEquiv_preserving n q t).integral_comp']
  simp_rw [twoCopyLiouville_circuit, layerMatrix_unflatten]
  change (∫ g : LayerSamples n q t, orderedLayerProduct (fun s => A s (g s)) (a, b) (i, j)
    ∂layerSamplesMeasure n q t) = _
  unfold layerSamplesMeasure
  rw [integral_orderedLayerProduct _ _ hA]
  have havg (s : Fin t) (x y : ChoiIndex (BasisWord n q)) :
      (∫ g, A s g x y ∂layerGateMeasure n q s.val) =
        layerChoi s (x.1, y.1) (x.2, y.2) := by
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    exact integral_layer_sample s (x₁, y₁) (x₂, y₂)
  simp_rw [havg]

end

end PC003844

#print axioms PC003844.registered_brickworkChoi_layer_product

/- Bond Haar averages resolved into local swap sectors. -/
namespace PC003844

noncomputable section

open MeasureTheory
open scoped BigOperators Classical

def twoSiteLeft {α β : Type} (x : TwoCopies (α × β)) : TwoCopies α := (x.1.1, x.2.1)

def twoSiteRight {α β : Type} (x : TwoCopies (α × β)) : TwoCopies β := (x.1.2, x.2.2)

private theorem twoSite_eq_iff {α β : Type} (x y : TwoCopies (α × β)) :
    x = y ↔ twoSiteLeft x = twoSiteLeft y ∧ twoSiteRight x = twoSiteRight y := by
  rcases x with ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩
  rcases y with ⟨⟨y₁, y₂⟩, ⟨y₃, y₄⟩⟩
  simp only [Prod.mk.injEq, twoSiteLeft, twoSiteRight]
  tauto

private theorem twoSite_one_entry {α β : Type} [DecidableEq α] [DecidableEq β]
    (x y : TwoCopies (α × β)) :
    (1 : PairMatrix (α × β)) x y =
      (1 : PairMatrix α) (twoSiteLeft x) (twoSiteLeft y) *
        (1 : PairMatrix β) (twoSiteRight x) (twoSiteRight y) := by
  simp only [Matrix.one_apply, twoSite_eq_iff x y]
  split_ifs <;> simp_all

private theorem twoSite_swap_entry {α β : Type} [DecidableEq α] [DecidableEq β]
    (x y : TwoCopies (α × β)) :
    (localSwap : PairMatrix (α × β)) x y =
      (localSwap : PairMatrix α) (twoSiteLeft x) (twoSiteLeft y) *
        (localSwap : PairMatrix β) (twoSiteRight x) (twoSiteRight y) := by
  simp only [localSwap, twoSite_eq_iff x y.swap]
  change (if (twoSiteLeft x = (twoSiteLeft y).swap ∧ twoSiteRight x = (twoSiteRight y).swap)
      then (1 : ℂ) else 0) = _
  split_ifs <;> simp_all

/-- The bond sign is the product of its two site signs. -/
theorem twoSite_swapSector_entry {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : Bool) (x y : TwoCopies (α × β)) :
    (swapSector σ : PairMatrix (α × β)) x y =
      (swapSector true : PairMatrix α) (twoSiteLeft x) (twoSiteLeft y) *
        (swapSector σ : PairMatrix β) (twoSiteRight x) (twoSiteRight y) +
      (swapSector false : PairMatrix α) (twoSiteLeft x) (twoSiteLeft y) *
        (swapSector (!σ) : PairMatrix β) (twoSiteRight x) (twoSiteRight y) := by
  cases σ <;>
    simp only [swapSector, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, twoSite_one_entry x y,
      twoSite_swap_entry x y] <;> ring

theorem haarChoi_entry_swapSectors {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι}
    (hxy : x ≠ y) (a b : ChoiIndex ι) :
    (∫ U : UnitaryOn ι, twoCopyChoi U.val a b ∂unitaryHaar ι) =
      ∑ σ : Bool, swapSector σ a.1 b.1 * swapSector σ b.2 a.2 /
        (swapSector σ : PairMatrix ι).trace := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  rw [haarTwoCopyTwirl_single_entry, haarTwoCopyTwirl_formula _ hxy]
  simp only [Fintype.sum_bool, Matrix.trace_mul_single, Matrix.add_apply, Matrix.smul_apply,
    div_eq_mul_inv, MulOpposite.op_one, one_smul]
  ring

theorem layerChoi_eq_bond_sectors {n q t : ℕ} (hq : 2 ≤ q) (s : Fin t)
    (a b : ChoiIndex (BasisWord n q)) :
    layerChoi (n := n) (q := q) s a b =
      if layerIdleCopies (s := s.val) a.1 = layerIdleCopies a.2 ∧
          layerIdleCopies (s := s.val) b.1 = layerIdleCopies b.2 then
        ∏ e : Bond n s.val, ∑ σ : Bool,
          swapSector σ (layerBondCopies e a.1) (layerBondCopies e b.1) *
            swapSector σ (layerBondCopies e b.2) (layerBondCopies e a.2) /
            (swapSector σ : PairMatrix (Fin q × Fin q)).trace
      else 0 := by
  let i : Fin q := ⟨0, by omega⟩
  let j : Fin q := ⟨1, by omega⟩
  have hneq : (i, i) ≠ (j, i) := fun h => zero_ne_one (congrArg (fun x => x.1.val) h)
  simp only [layerChoi_eq_bond_haar, haarChoi_entry_swapSectors hneq, layerBondChoiIndex]

def swapDimension (q : ℝ) (s : Bool) : ℝ := q * (q + spin s) / 2

theorem swapDimension_eq_trace (q : ℕ) (s : Bool) :
    swapDimension q s = ((swapSector s : PairMatrix (Fin q)).trace).re := by
  rw [swapSector_trace, Fintype.card_fin]
  cases s <;> simp [swapDimension, spin]

theorem sum_bond_swapDimensions (q : ℝ) (s : Bool) :
    swapDimension q true * swapDimension q s + swapDimension q false * swapDimension q (!s) =
      swapDimension (q ^ 2) s := by
  cases s <;> simp [swapDimension, spin] <;> ring

private theorem swapDimension_eq_edgeStep {q : ℝ} (hq : q ≠ 0) (a b : Bool) :
    swapDimension q (a == b) = q ^ 2 * edgeStep (1 / q) a b := by
  cases a <;> cases b <;>
    simp [swapDimension, edgeStep, edgeWeight, spin] <;> field_simp [hq]

/-- In cumulative parity coordinates, bond resampling is the single-spin heat bath. -/
theorem bondSwapResampling_eq_heatBath {q : ℝ} (hq : q ≠ 0) (a b c : Bool) :
    swapDimension q (a == c) * swapDimension q (c == b) /
      swapDimension (q ^ 2) (a == b) = heatBath (1 / q) a b c := by
  rw [swapDimension_eq_edgeStep hq a c, swapDimension_eq_edgeStep hq c b,
    swapDimension_eq_edgeStep (pow_ne_zero _ hq) a b, heatBath]
  rw [one_div_pow, show (q ^ 2 : ℝ) ^ 2 = q ^ 4 by ring]
  rw [show q ^ 2 * edgeStep (1 / q) a c * (q ^ 2 * edgeStep (1 / q) c b) =
      q ^ 4 * (edgeStep (1 / q) a c * edgeStep (1 / q) c b) by ring]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hq)]

end

end PC003844

#print axioms PC003844.twoSite_swapSector_entry
#print axioms PC003844.layerChoi_eq_bond_sectors
#print axioms PC003844.swapDimension_eq_trace
#print axioms PC003844.sum_bond_swapDimensions
#print axioms PC003844.bondSwapResampling_eq_heatBath

/- Site and bond coordinates for the two-copy channels and sector projectors. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

abbrev SignConfig (n : ℕ) := Fin n → Bool

def copySites {n q : ℕ} (x : TwoCopies (BasisWord n q)) (i : Fin n) : TwoCopies (Fin q) :=
  (x.1 i, x.2 i)

def copySitesEquiv (n q : ℕ) : TwoCopies (BasisWord n q) ≃ (Fin n → TwoCopies (Fin q)) where
  toFun := copySites
  invFun x := (fun i => (x i).1, fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def choiSites {n q : ℕ} (x : ChoiIndex (BasisWord n q)) (i : Fin n) : ChoiIndex (Fin q) :=
  (copySites x.1 i, copySites x.2 i)

def choiSitesEquiv (n q : ℕ) : ChoiIndex (BasisWord n q) ≃ (Fin n → ChoiIndex (Fin q)) where
  toFun := choiSites
  invFun x := ((copySitesEquiv n q).symm (fun i => (x i).1),
    (copySitesEquiv n q).symm (fun i => (x i).2))
  left_inv _ := rfl
  right_inv _ := rfl

def bondChoiEquiv (q : ℕ) :
    ChoiIndex (Fin q) × ChoiIndex (Fin q) ≃ ChoiIndex (Fin q × Fin q) where
  toFun x := (((x.1.1.1, x.2.1.1), (x.1.1.2, x.2.1.2)),
    ((x.1.2.1, x.2.2.1), (x.1.2.2, x.2.2.2)))
  invFun x := ((twoSiteLeft x.1, twoSiteLeft x.2), (twoSiteRight x.1, twoSiteRight x.2))
  left_inv _ := rfl
  right_inv _ := rfl

def layerChoiEquiv (n q s : ℕ) : ChoiIndex (BasisWord n q) ≃
    (Bond n s → ChoiIndex (Fin q × Fin q)) × (IdleSite n s → ChoiIndex (Fin q)) :=
  (choiSitesEquiv n q).trans
    ((layerSiteEquiv n s (ChoiIndex (Fin q))).trans
      ((Equiv.piCongrRight (fun _ : Bond n s => bondChoiEquiv q)).prodCongr (Equiv.refl _)))

@[simp] theorem layerChoiEquiv_bond {n q s : ℕ} (a : ChoiIndex (BasisWord n q))
    (b : Bond n s) :
    (layerChoiEquiv n q s a).1 b = layerBondChoiIndex b a := rfl

@[simp] theorem layerChoiEquiv_idle {n q s : ℕ} (a : ChoiIndex (BasisWord n q))
    (i : IdleSite n s) :
    (layerChoiEquiv n q s a).2 i = choiSites a i.val := rfl

theorem layerChoiEquiv_idle_eq_iff {n q s : ℕ} (a b : ChoiIndex (BasisWord n q)) :
    (layerChoiEquiv n q s a).2 = (layerChoiEquiv n q s b).2 ↔
      layerIdleCopies (s := s) a.1 = layerIdleCopies b.1 ∧
        layerIdleCopies (s := s) a.2 = layerIdleCopies b.2 := by
  constructor
  · intro h
    have he (i : IdleSite n s) : choiSites a i.val = choiSites b i.val := congrFun h i
    refine ⟨Prod.ext (funext fun i => congrArg (fun z => z.1.1) (he i))
        (funext fun i => congrArg (fun z => z.1.2) (he i)),
      Prod.ext (funext fun i => congrArg (fun z => z.2.1) (he i))
        (funext fun i => congrArg (fun z => z.2.2) (he i))⟩
  · rintro ⟨h₁, h₂⟩
    funext i
    exact Prod.ext
      (Prod.ext (congrFun (congrArg Prod.fst h₁) i) (congrFun (congrArg Prod.snd h₁) i))
      (Prod.ext (congrFun (congrArg Prod.fst h₂) i) (congrFun (congrArg Prod.snd h₂) i))

/-- Separate a product over sites into endpoint factors and idle factors. -/
theorem prod_sites_eq_bonds_mul_idle {R : Type} [CommMonoid R] {n s : ℕ} (f : Fin n → R) :
    (∏ i, f i) = (∏ b : Bond n s, f b.val * f (rightSite b)) *
      ∏ i : IdleSite n s, f i.val := by
  let e := bondOrIdle n s
  calc
    _ = ∏ x, f (e x) := (Fintype.prod_equiv e _ f (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
      simp only [e, Fintype.prod_bool, bondOrIdle_inl, bondOrIdle_inr,
        bondEndpoint_left, bondEndpoint_right]
      congr 1
      exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

/-- Entry of the tensor product of the local swap projectors on the full chain. -/
def siteSector {n q : ℕ} (σ : SignConfig n) : PairMatrix (BasisWord n q) :=
  fun a b => ∏ i : Fin n, swapSector (σ i) (copySites a i) (copySites b i)

def siteDimension {n : ℕ} (q : ℝ) (σ : SignConfig n) : ℝ :=
  ∏ i, swapDimension q (σ i)

theorem siteSector_trace {n q : ℕ} (σ : SignConfig n) :
    (siteSector (q := q) σ).trace = (siteDimension q σ : ℂ) := by
  unfold Matrix.trace siteDimension
  rw [Complex.ofReal_prod]
  let e := copySitesEquiv n q
  calc
    _ = ∑ x : Fin n → TwoCopies (Fin q), ∏ i, swapSector (σ i) (x i) (x i) := by
      apply Fintype.sum_equiv e
      intro x
      rfl
    _ = ∏ i, (swapSector (σ i) : PairMatrix (Fin q)).trace :=
      (Fintype.prod_sum (fun i (x : TwoCopies (Fin q)) => swapSector (σ i) x x)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [swapSector_trace, Fintype.card_fin]
      cases σ i <;> simp [swapDimension, spin]

end

end PC003844

#print axioms PC003844.layerChoiEquiv_idle_eq_iff
#print axioms PC003844.prod_sites_eq_bonds_mul_idle
#print axioms PC003844.siteSector_trace

/- Action of one averaged Haar bond on product swap-sector states. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

theorem swapDimension_pos {q : ℝ} (hq : 1 < q) (b : Bool) :
    0 < swapDimension q b := by
  have h₁ : 0 < q - 1 := sub_pos.mpr hq
  have h₂ : 0 < q := by linarith
  cases b <;> simp only [swapDimension, spin, Bool.false_eq_true, ite_true, ite_false,
    ← sub_eq_add_neg] <;> positivity

def signProduct (p : Bool × Bool) : Bool := p.1 == p.2

def pairDimension (q : ℝ) (p : Bool × Bool) : ℝ :=
  swapDimension q p.1 * swapDimension q p.2

def bondKernel (q : ℝ) (p u : Bool × Bool) : ℝ :=
  if signProduct u = signProduct p then pairDimension q u / swapDimension (q ^ 2) (signProduct p)
  else 0

theorem swapSector_trace_site (q : ℕ) (σ : Bool) :
    (swapSector σ : PairMatrix (Fin q)).trace = (swapDimension q σ : ℂ) := by
  rw [swapSector_trace, Fintype.card_fin]
  cases σ <;> simp [swapDimension, spin]

theorem swapSector_trace_bond (q : ℕ) (σ : Bool) :
    (swapSector σ : PairMatrix (Fin q × Fin q)).trace = (swapDimension ((q : ℝ) ^ 2) σ : ℂ) := by
  rw [swapSector_trace, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  cases σ <;> simp [swapDimension, spin, pow_two]

def bondSectorEntry {q : ℕ} (p : Bool × Bool) (x : ChoiIndex (Fin q × Fin q)) : ℂ :=
  swapSector p.1 (twoSiteLeft x.1) (twoSiteLeft x.2) *
    swapSector p.2 (twoSiteRight x.1) (twoSiteRight x.2)

theorem bondProjector_eq_sum {q : ℕ} (σ : Bool) (x : ChoiIndex (Fin q × Fin q)) :
    swapSector σ x.1 x.2 =
      ∑ p : Bool × Bool, if signProduct p = σ then bondSectorEntry p x else 0 := by
  rw [twoSite_swapSector_entry, Fintype.sum_prod_type]
  cases σ <;> simp [signProduct, bondSectorEntry, add_comm]

private theorem swapSector_paired_sum {ι : Type} [Fintype ι] [DecidableEq ι] (σ τ : Bool) :
    (∑ x : ChoiIndex ι, swapSector σ x.2 x.1 * swapSector τ x.1 x.2) =
      if σ = τ then (swapSector τ : PairMatrix ι).trace else 0 := by
  calc
    _ = ((swapSector τ : PairMatrix ι) * swapSector σ).trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mul_comm]
    _ = _ := by
      cases σ <;> cases τ <;>
        simp [swapSector_sq, swapSector_orthogonal, swapSector_orthogonal']

private theorem bondSector_paired_sum {q : ℕ} (p u : Bool × Bool) :
    (∑ y : ChoiIndex (Fin q × Fin q), bondSectorEntry p y.swap * bondSectorEntry u y) =
      if p = u then (pairDimension q u : ℂ) else 0 := by
  let e := bondChoiEquiv q
  have hsum (x : ChoiIndex (Fin q) × ChoiIndex (Fin q)) :
      bondSectorEntry p (e x).swap * bondSectorEntry u (e x) =
        (swapSector p.1 x.1.2 x.1.1 * swapSector u.1 x.1.1 x.1.2) *
          (swapSector p.2 x.2.2 x.2.1 * swapSector u.2 x.2.1 x.2.2) := by
    simp only [e, bondChoiEquiv, Equiv.coe_fn_mk, bondSectorEntry, twoSiteLeft, twoSiteRight,
      Prod.swap]
    ring
  rw [← e.sum_comp]
  simp_rw [hsum]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [swapSector_paired_sum, swapSector_paired_sum, swapSector_trace_site, swapSector_trace_site]
  simp only [Prod.ext_iff, pairDimension, Complex.ofReal_mul]
  split_ifs <;> simp_all

theorem bondProjector_paired_sum {q : ℕ} (σ : Bool) (p : Bool × Bool) :
    (∑ y : ChoiIndex (Fin q × Fin q), swapSector σ y.2 y.1 * bondSectorEntry p y) =
      if signProduct p = σ then (pairDimension q p : ℂ) else 0 := by
  simp_rw [show ∀ y : ChoiIndex (Fin q × Fin q), swapSector σ y.2 y.1 =
    ∑ u : Bool × Bool, if signProduct u = σ then bondSectorEntry u y.swap else 0
    from fun y => bondProjector_eq_sum σ y.swap]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, bondSector_paired_sum]
  rw [Finset.sum_eq_single p]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

def bondTransfer (q : ℕ) : ChoiMatrix (Fin q × Fin q) := fun x y =>
  ∑ σ : Bool, swapSector σ x.1 x.2 * swapSector σ y.2 y.1 /
    (swapSector σ : PairMatrix (Fin q × Fin q)).trace

private theorem pairDimension_ne_zero {q : ℕ} (hq : 2 ≤ q) (u : Bool × Bool) :
    (pairDimension q u : ℂ) ≠ 0 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  exact Complex.ofReal_ne_zero.mpr
    (mul_pos (swapDimension_pos hq' _) (swapDimension_pos hq' _)).ne'

private theorem bondKernel_normalized_sum {q : ℕ} (hq : 2 ≤ q) (p : Bool × Bool)
    (x : ChoiIndex (Fin q × Fin q)) :
    (∑ u : Bool × Bool, (bondSectorEntry u x / (pairDimension q u : ℂ)) *
      (bondKernel q p u : ℂ)) =
    swapSector (signProduct p) x.1 x.2 /
      (swapDimension ((q : ℝ) ^ 2) (signProduct p) : ℂ) := by
  rw [bondProjector_eq_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : signProduct u = signProduct p
  · simp only [h, ite_true, bondKernel, Complex.ofReal_div]
    field_simp [pairDimension_ne_zero hq u]
  · simp [bondKernel, h]

theorem bondTransfer_normalized {q : ℕ} (hq : 2 ≤ q) (p : Bool × Bool)
    (x : ChoiIndex (Fin q × Fin q)) :
    (∑ y : ChoiIndex (Fin q × Fin q),
      bondTransfer q x y * (bondSectorEntry p y / (pairDimension q p : ℂ))) =
      ∑ u : Bool × Bool, (bondSectorEntry u x / (pairDimension q u : ℂ)) *
        (bondKernel q p u : ℂ) := by
  rw [bondKernel_normalized_sum hq]
  have hl : (∑ y : ChoiIndex (Fin q × Fin q),
      bondTransfer q x y * (bondSectorEntry p y / (pairDimension q p : ℂ))) =
      swapSector (signProduct p) x.1 x.2 /
        (swapDimension ((q : ℝ) ^ 2) (signProduct p) : ℂ) := by
    simp only [bondTransfer, Finset.sum_mul, swapSector_trace_bond]
    rw [Finset.sum_comm]
    calc
      _ = ∑ σ : Bool,
          swapSector σ x.1 x.2 / (swapDimension ((q : ℝ) ^ 2) σ : ℂ) *
            ((∑ y : ChoiIndex (Fin q × Fin q), swapSector σ y.2 y.1 * bondSectorEntry p y) /
              (pairDimension q p : ℂ)) := by
        apply Finset.sum_congr rfl
        intro σ _
        simp only [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by
        simp_rw [bondProjector_paired_sum]
        rw [Finset.sum_eq_single (signProduct p)]
        · simp [pairDimension_ne_zero hq p]
        · intro σ _ hσ
          simp [Ne.symm hσ]
        · simp
  exact hl

theorem bondTransfer_factor {q : ℕ} (hq : 2 ≤ q) (x y : ChoiIndex (Fin q × Fin q)) :
    bondTransfer q x y = ∑ u : Bool × Bool, ∑ p : Bool × Bool,
      (bondSectorEntry u x / (pairDimension q u : ℂ)) *
        (bondKernel q p u : ℂ) * bondSectorEntry p y.swap := by
  calc
    _ = ∑ σ : Bool, (swapSector σ x.1 x.2 /
          (swapDimension ((q : ℝ) ^ 2) σ : ℂ)) *
        ∑ p : Bool × Bool, if signProduct p = σ then bondSectorEntry p y.swap else 0 := by
      unfold bondTransfer
      apply Finset.sum_congr rfl
      intro σ _
      rw [← bondProjector_eq_sum, swapSector_trace_bond]
      simp only [Prod.swap]
      ring
    _ = ∑ p : Bool × Bool, (swapSector (signProduct p) x.1 x.2 /
          (swapDimension ((q : ℝ) ^ 2) (signProduct p) : ℂ)) * bondSectorEntry p y.swap := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_eq_single (signProduct p)]
      · simp
      · intro σ _ h
        simp [Ne.symm h]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_mul, bondKernel_normalized_sum hq]

end

end PC003844

#print axioms PC003844.bondProjector_eq_sum
#print axioms PC003844.bondProjector_paired_sum
#print axioms PC003844.bondTransfer_normalized
#print axioms PC003844.bondTransfer_factor

/- Classical sign transition and its intertwining with one averaged quantum layer. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

def layerSigns {n s : ℕ} (b : Bond n s) (σ : SignConfig n) : Bool × Bool :=
  (σ b.val, σ (rightSite b))

def layerIdleSigns {n s : ℕ} (σ : SignConfig n) : IdleSite n s → Bool :=
  fun i => σ i.val

def layerSignKernel {n : ℕ} (q : ℝ) (s : ℕ) (σ τ : SignConfig n) : ℝ :=
  if layerIdleSigns (s := s) τ = layerIdleSigns σ then
    ∏ b : Bond n s, bondKernel q (layerSigns b σ) (layerSigns b τ)
  else 0

def layerTransfer {n q t : ℕ} (s : Fin t) : ChoiMatrix (BasisWord n q) :=
  fun x y => layerChoi s (x.1, y.1) (x.2, y.2)

theorem layerTransfer_eq_bonds {n q t : ℕ} (hq : 2 ≤ q) (s : Fin t)
    (x y : ChoiIndex (BasisWord n q)) :
    layerTransfer s x y =
      if (layerChoiEquiv n q s.val y).2 = (layerChoiEquiv n q s.val x).2 then
        ∏ b : Bond n s.val,
          bondTransfer q ((layerChoiEquiv n q s.val x).1 b) ((layerChoiEquiv n q s.val y).1 b)
      else 0 := by
  simp only [layerTransfer, layerChoi_eq_bond_sectors hq, eq_comm (a := (layerChoiEquiv n q s.val y).2),
    layerChoiEquiv_idle_eq_iff, bondTransfer, layerChoiEquiv_bond, layerBondChoiIndex]

def localNormalized (q : ℕ) (σ : Bool) (x : ChoiIndex (Fin q)) : ℂ :=
  swapSector σ x.1 x.2 / (swapDimension q σ : ℂ)

def signSynthesis (n q : ℕ) : Matrix (ChoiIndex (BasisWord n q)) (SignConfig n) ℂ :=
  fun x σ => ∏ i : Fin n, localNormalized q (σ i) (choiSites x i)

def signAnalysis (n q : ℕ) : Matrix (SignConfig n) (ChoiIndex (BasisWord n q)) ℂ :=
  fun σ x => siteSector σ x.2 x.1

theorem signSynthesis_eq_sector {n q : ℕ} (x : ChoiIndex (BasisWord n q)) (σ : SignConfig n) :
    signSynthesis n q x σ = siteSector σ x.1 x.2 / (siteDimension q σ : ℂ) := by
  simp only [signSynthesis, localNormalized, choiSites, siteSector, siteDimension, Complex.ofReal_prod,
    Finset.prod_div_distrib]

private theorem signSynthesis_layer {n q s : ℕ} (x : ChoiIndex (BasisWord n q)) (σ : SignConfig n) :
    signSynthesis n q x σ =
      (∏ b : Bond n s, bondSectorEntry (layerSigns b σ) ((layerChoiEquiv n q s x).1 b) /
        (pairDimension q (layerSigns b σ) : ℂ)) *
      ∏ i : IdleSite n s, localNormalized q (layerIdleSigns σ i) ((layerChoiEquiv n q s x).2 i) := by
  unfold signSynthesis
  rw [prod_sites_eq_bonds_mul_idle (s := s)]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  simp only [localNormalized, layerSigns, bondSectorEntry, pairDimension, Complex.ofReal_mul,
    layerChoiEquiv_bond]
  rw [div_mul_div_comm]
  rfl

private theorem product_sum_with_fixed_coordinate {X I A C R : Type}
    [Fintype X] [Fintype I] [Fintype A] [Fintype C]
    [CommSemiring R] (e : X ≃ (I → A) × C) (c : C) (f : I → A → R) (h : C → R) :
    (∑ x : X, if (e x).2 = c then (∏ i, f i ((e x).1 i)) * h (e x).2 else 0) =
      (∏ i, ∑ a, f i a) * h c := by
  calc
    _ = ∑ z : (I → A) × C, if z.2 = c then (∏ i, f i (z.1 i)) * h z.2 else 0 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, ← Fintype.prod_sum]

def signTransition {n : ℕ} (q : ℕ) (s : ℕ) : Matrix (SignConfig n) (SignConfig n) ℂ :=
  fun τ σ => (layerSignKernel q s σ τ : ℂ)

/-- Multiplying by the averaged layer sends normalized sign projectors through the sign kernel. -/
theorem layerTransfer_signSynthesis {n q t : ℕ} (hq : 2 ≤ q) (s : Fin t) :
    (layerTransfer (n := n) (q := q) s * signSynthesis n q :
      Matrix (ChoiIndex (BasisWord n q)) (SignConfig n) ℂ) =
      signSynthesis n q * signTransition (n := n) q s.val := by
  ext x σ
  simp only [Matrix.mul_apply]
  let e := layerChoiEquiv n q s.val
  let f (b : Bond n s.val) (v : ChoiIndex (Fin q × Fin q)) :=
    bondTransfer q ((e x).1 b) v *
      (bondSectorEntry (layerSigns b σ) v / (pairDimension q (layerSigns b σ) : ℂ))
  let g (b : Bond n s.val) (u : Bool × Bool) :=
    (bondSectorEntry u ((e x).1 b) / (pairDimension q u : ℂ)) *
      (bondKernel q (layerSigns b σ) u : ℂ)
  let h (z : IdleSite n s.val → Bool) :=
    ∏ i, localNormalized q (z i) ((e x).2 i)
  calc
    _ = (∏ b, ∑ v, f b v) * h (layerIdleSigns σ) := by
      rw [← product_sum_with_fixed_coordinate e (e x).2 f
        (fun z => ∏ i, localNormalized q (layerIdleSigns σ i) (z i))]
      apply Finset.sum_congr rfl
      intro y _
      rw [layerTransfer_eq_bonds hq, signSynthesis_layer (s := s.val)]
      by_cases hy : ((layerChoiEquiv n q s.val) y).2 = ((layerChoiEquiv n q s.val) x).2
      · simp only [e, hy, ite_true, f]
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
      · simp only [e, hy, ite_false, zero_mul]
    _ = (∏ b, ∑ u, g b u) * h (layerIdleSigns σ) := by
      congr 1
      exact Finset.prod_congr rfl fun b _ => bondTransfer_normalized hq (layerSigns b σ) ((e x).1 b)
    _ = _ := by
      let e' := layerSiteEquiv n s.val Bool
      rw [← product_sum_with_fixed_coordinate e' (layerIdleSigns σ) g h]
      apply Finset.sum_congr rfl
      intro τ _
      rw [signSynthesis_layer (s := s.val)]
      have he₁ (b : Bond n s.val) : (e' τ).1 b = layerSigns b τ := rfl
      have he₂ : (e' τ).2 = layerIdleSigns τ := rfl
      by_cases hτ : layerIdleSigns (s := s.val) τ = layerIdleSigns σ
      · simp only [he₁, he₂, signTransition, layerSignKernel, hτ, ite_true, Complex.ofReal_prod,
          g, h, e, Finset.prod_mul_distrib]
        ac_rfl
      · simp only [he₂, signTransition, layerSignKernel, hτ, ite_false, Complex.ofReal_zero, mul_zero]

end

end PC003844

#print axioms PC003844.layerTransfer_eq_bonds
#print axioms PC003844.signSynthesis_eq_sector
#print axioms PC003844.layerTransfer_signSynthesis

/- Factorization of the registered circuit into sign transitions and swap projectors. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private def signPairsEquiv (n s : ℕ) [IsEmpty (IdleSite n s)] :
    SignConfig n ≃ (Bond n s → Bool × Bool) where
  toFun σ := fun b => layerSigns b σ
  invFun f := (layerSiteEquiv n s Bool).symm (f, fun i => isEmptyElim i)
  left_inv σ := by
    have h : ((fun b => layerSigns b σ), (fun i : IdleSite n s => isEmptyElim i)) =
        layerSiteEquiv n s Bool σ := Prod.ext rfl (Subsingleton.elim _ _)
    change (layerSiteEquiv n s Bool).symm (fun b => layerSigns b σ, fun i => isEmptyElim i) = σ
    rw [h, Equiv.symm_apply_apply]
  right_inv f := congrArg Prod.fst ((layerSiteEquiv n s Bool).apply_symm_apply
    (f, fun i => isEmptyElim i))

private theorem signSynthesis_covered {n q s : ℕ} [IsEmpty (IdleSite n s)]
    (x : ChoiIndex (BasisWord n q)) (τ : SignConfig n) :
    signSynthesis n q x τ =
      ∏ b : Bond n s, bondSectorEntry (layerSigns b τ) ((layerChoiEquiv n q s x).1 b) /
        (pairDimension q (layerSigns b τ) : ℂ) := by
  simp only [signSynthesis_layer (s := s), Fintype.prod_empty (ι := IdleSite n s), mul_one]

private theorem signAnalysis_covered {n q s : ℕ} [IsEmpty (IdleSite n s)]
    (y : ChoiIndex (BasisWord n q)) (σ : SignConfig n) :
    signAnalysis n q σ y =
      ∏ b : Bond n s, bondSectorEntry (layerSigns b σ) ((layerChoiEquiv n q s y).1 b).swap := by
  simp only [signAnalysis, siteSector, prod_sites_eq_bonds_mul_idle (s := s),
    Fintype.prod_empty (ι := IdleSite n s), mul_one]
  rfl

private theorem signTransition_covered {n q s : ℕ} [IsEmpty (IdleSite n s)]
    (τ σ : SignConfig n) :
    signTransition (n := n) q s τ σ =
      ∏ b : Bond n s, (bondKernel q (layerSigns b σ) (layerSigns b τ) : ℂ) := by
  unfold signTransition layerSignKernel
  rw [ite_eq_left (Subsingleton.elim (layerIdleSigns τ) (layerIdleSigns σ)), Complex.ofReal_prod]

/-- Full coverage in the first layer resolves the input and output into site swap signs. -/
theorem layerTransfer_covered {n q t : ℕ} (hq : 2 ≤ q) (s : Fin t)
    [IsEmpty (IdleSite n s.val)] :
    layerTransfer (n := n) (q := q) s =
      (signSynthesis n q * signTransition (n := n) q s.val :
        Matrix (ChoiIndex (BasisWord n q)) (SignConfig n) ℂ) * signAnalysis n q := by
  ext x y
  rw [layerTransfer_eq_bonds hq, ite_eq_left (Subsingleton.elim _ _), Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Finset.mul_sum, signSynthesis_covered (s := s.val),
    signTransition_covered, signAnalysis_covered (s := s.val)]
  let e := signPairsEquiv n s.val
  let f (b : Bond n s.val) (u p : Bool × Bool) :=
    (bondSectorEntry u ((layerChoiEquiv n q s.val x).1 b) / (pairDimension q u : ℂ)) *
      (bondKernel q p u : ℂ) * bondSectorEntry p ((layerChoiEquiv n q s.val y).1 b).swap
  calc
    _ = ∑ u : Bond n s.val → Bool × Bool, ∑ p : Bond n s.val → Bool × Bool,
          ∏ b, f b (u b) (p b) := by
      simp_rw [bondTransfer_factor hq, Fintype.prod_sum]
      rfl
    _ = ∑ τ : SignConfig n, ∑ σ : SignConfig n, ∏ b, f b (e τ b) (e σ b) := by
      calc
        _ = ∑ τ : SignConfig n, ∑ p : Bond n s.val → Bool × Bool, ∏ b, f b (e τ b) (p b) :=
          (e.sum_comp (fun u => ∑ p : Bond n s.val → Bool × Bool, ∏ b, f b (u b) (p b))).symm
        _ = _ := Finset.sum_congr rfl fun τ _ =>
          (e.sum_comp (fun p => ∏ b, f b (e τ b) (p b))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro τ _
      apply Finset.sum_congr rfl
      intro σ _
      have he (u : SignConfig n) (b : Bond n s.val) : e u b = layerSigns b u := rfl
      simp only [f, he, Finset.prod_mul_distrib, mul_assoc]

private theorem transferProduct_intertwines {ι κ α : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Q : α → Matrix ι ι ℂ) (T : α → Matrix κ κ ℂ)
    (V : Matrix ι κ ℂ) (h : ∀ i, Q i * V = V * T i) (l : List α) :
    (l.foldl (fun acc i => Q i * acc) 1) * V = V * l.foldl (fun acc i => T i * acc) 1 := by
  have fold (l : List α) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hAB : A * V = V * B) :
      (l.foldl (fun acc i => Q i * acc) A) * V = V * l.foldl (fun acc i => T i * acc) B := by
    induction l generalizing A B with
    | nil => exact hAB
    | cons i l ih =>
      simp only [List.foldl_cons]
      apply ih
      rw [Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, h i, Matrix.mul_assoc]
  exact fold l 1 1 (by simp)

def circuitSignTransition (n q t : ℕ) : Matrix (SignConfig n) (SignConfig n) ℂ :=
  orderedLayerProduct (fun s : Fin t => signTransition q s.val)

theorem circuitTransfer_factor {n q t : ℕ} (hq : 2 ≤ q) (hn : Even n) (ht : 0 < t) :
    orderedLayerProduct (fun s : Fin t => layerTransfer (n := n) (q := q) s) =
      signSynthesis n q * circuitSignTransition n q t * signAnalysis n q := by
  cases t with
  | zero => omega
  | succ t =>
    let V := signSynthesis n q
    let A := signAnalysis n q
    let Q (s : Fin (t + 1)) := layerTransfer (n := n) (q := q) s
    let T (s : Fin (t + 1)) := signTransition (n := n) q s.val
    have : IsEmpty (IdleSite n (0 : Fin (t + 1)).val) := firstLayer_idle_empty n hn
    have hfirst : Q 0 = V * T 0 * A := layerTransfer_covered hq 0
    have htail : orderedLayerProduct (fun s : Fin t => Q s.succ) * V =
        V * orderedLayerProduct (fun s : Fin t => T s.succ) :=
      transferProduct_intertwines _ _ V (fun s : Fin t => layerTransfer_signSynthesis hq s.succ)
        (List.finRange t)
    change orderedLayerProduct Q = V * orderedLayerProduct T * A
    rw [orderedLayerProduct_succ Q, orderedLayerProduct_succ T, hfirst]
    simp only [← Matrix.mul_assoc, htail]

theorem registered_brickworkChoi_signs {n q t : ℕ} (hq : 2 ≤ q) (hn : Even n) (ht : 0 < t)
    (a b i j : TwoCopies (BasisWord n q)) :
    brickworkChoi n q t (a, i) (b, j) =
      (signSynthesis n q * circuitSignTransition n q t * signAnalysis n q) (a, b) (i, j) := by
  rw [registered_brickworkChoi_layer_product]
  exact congrArg (fun P : ChoiMatrix (BasisWord n q) => P (a, b) (i, j))
    (circuitTransfer_factor hq hn ht)

end

end PC003844

#print axioms PC003844.layerTransfer_covered
#print axioms PC003844.circuitTransfer_factor
#print axioms PC003844.registered_brickworkChoi_signs

/- Stochastic and reversible structure of the classical layer kernel. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

theorem siteDimension_pos {n : ℕ} {q : ℝ} (hq : 1 < q) (σ : SignConfig n) :
    0 < siteDimension q σ :=
  Finset.prod_pos (fun i _ => swapDimension_pos hq (σ i))

private theorem sum_pairDimension_matching (q : ℝ) (σ : Bool) :
    (∑ p : Bool × Bool, if signProduct p = σ then pairDimension q p else 0) =
      swapDimension (q ^ 2) σ := by
  rw [← sum_bond_swapDimensions]
  rw [Fintype.sum_prod_type]
  cases σ <;> simp [pairDimension, signProduct, add_comm]

theorem bondKernel_sum {q : ℝ} (hq : 1 < q) (p : Bool × Bool) :
    ∑ u : Bool × Bool, bondKernel q p u = 1 := by
  have hq2 : 1 < q ^ 2 := by nlinarith [sq_nonneg (q - 1)]
  calc
    _ = (∑ u : Bool × Bool, if signProduct u = signProduct p then pairDimension q u else 0) /
        swapDimension (q ^ 2) (signProduct p) := by
      simp only [bondKernel, Finset.sum_div, ite_div, zero_div]
    _ = 1 := by rw [sum_pairDimension_matching, div_self (swapDimension_pos hq2 _).ne']

theorem bondKernel_nonneg {q : ℝ} (hq : 1 < q) (p u : Bool × Bool) :
    0 ≤ bondKernel q p u := by
  have hq2 : 1 < q ^ 2 := by nlinarith [sq_nonneg (q - 1)]
  unfold bondKernel
  split_ifs
  · exact div_nonneg (mul_pos (swapDimension_pos hq _) (swapDimension_pos hq _)).le
      (swapDimension_pos hq2 _).le
  · rfl

theorem bondKernel_balance (q : ℝ) (p u : Bool × Bool) :
    pairDimension q p * bondKernel q p u = pairDimension q u * bondKernel q u p := by
  by_cases h : signProduct u = signProduct p
  · simp only [bondKernel, h, ite_true]
    ring
  · simp [bondKernel, h, Ne.symm h]

theorem layerSignKernel_sum {n : ℕ} {q : ℝ} (hq : 1 < q) (s : ℕ) (σ : SignConfig n) :
    ∑ τ : SignConfig n, layerSignKernel q s σ τ = 1 := by
  let e := layerSiteEquiv n s Bool
  calc
    _ = ∑ τ : SignConfig n, if (e τ).2 = layerIdleSigns σ then
          (∏ b : Bond n s, bondKernel q (layerSigns b σ) ((e τ).1 b)) * 1 else 0 := by
      simp only [mul_one]
      rfl
    _ = (∏ b : Bond n s, ∑ u : Bool × Bool, bondKernel q (layerSigns b σ) u) * 1 := by
      convert product_sum_with_fixed_coordinate e
        (layerIdleSigns σ) (fun b => bondKernel q (layerSigns b σ)) (fun _ => (1 : ℝ)) using 1
      apply Finset.sum_congr rfl
      intro τ _
      by_cases h : (e τ).2 = layerIdleSigns σ <;> simp only [h, ite_true, ite_false]
    _ = _ := by simp [bondKernel_sum hq]

theorem layerSignKernel_nonneg {n : ℕ} {q : ℝ} (hq : 1 < q) (s : ℕ) (σ τ : SignConfig n) :
    0 ≤ layerSignKernel q s σ τ := by
  unfold layerSignKernel
  split_ifs
  · exact Finset.prod_nonneg (fun b _ => bondKernel_nonneg hq _ _)
  · rfl

theorem layerSignKernel_balance {n : ℕ} (q : ℝ) (s : ℕ) (σ τ : SignConfig n) :
    siteDimension q σ * layerSignKernel q s σ τ =
      siteDimension q τ * layerSignKernel q s τ σ := by
  by_cases h : layerIdleSigns (s := s) τ = layerIdleSigns σ
  · have hs (u : SignConfig n) :
        siteDimension q u = (∏ b : Bond n s, pairDimension q (layerSigns b u)) *
          ∏ i : IdleSite n s, swapDimension q (u i.val) :=
      prod_sites_eq_bonds_mul_idle (fun i => swapDimension q (u i))
    have hi : (∏ i : IdleSite n s, swapDimension q (σ i.val)) =
        ∏ i : IdleSite n s, swapDimension q (τ i.val) := by
      exact Finset.prod_congr rfl (fun i _ => congrArg (swapDimension q) ((congrFun h i).symm))
    have hστ : layerSignKernel q s σ τ =
        ∏ b : Bond n s, bondKernel q (layerSigns b σ) (layerSigns b τ) := by
      unfold layerSignKernel
      rw [ite_eq_left h]
    have hτσ : layerSignKernel q s τ σ =
        ∏ b : Bond n s, bondKernel q (layerSigns b τ) (layerSigns b σ) := by
      unfold layerSignKernel
      rw [ite_eq_left h.symm]
    rw [hστ, hτσ, hs σ, hs τ, hi]
    calc
      _ = (∏ b : Bond n s, pairDimension q (layerSigns b σ) *
          bondKernel q (layerSigns b σ) (layerSigns b τ)) *
            ∏ i : IdleSite n s, swapDimension q (τ i.val) := by
        rw [Finset.prod_mul_distrib]
        ac_rfl
      _ = (∏ b : Bond n s, pairDimension q (layerSigns b τ) *
          bondKernel q (layerSigns b τ) (layerSigns b σ)) *
            ∏ i : IdleSite n s, swapDimension q (τ i.val) := by
        congr 1
        exact Finset.prod_congr rfl (fun _ _ => bondKernel_balance q _ _)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        ac_rfl
  · simp [layerSignKernel, h, Ne.symm h]

def chainSpin {n : ℕ} (σ : SignConfig n) : ℝ := ∏ i, spin (σ i)

theorem spin_signProduct (p : Bool × Bool) :
    spin (signProduct p) = spin p.1 * spin p.2 := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> norm_num [signProduct, spin]

theorem layerSignKernel_preserves_spin {n : ℕ} {q : ℝ} {s : ℕ} {σ τ : SignConfig n}
    (hK : layerSignKernel q s σ τ ≠ 0) : chainSpin σ = chainSpin τ := by
  have hi : layerIdleSigns (s := s) τ = layerIdleSigns σ := by
    by_contra h
    exact hK (by simp [layerSignKernel, h])
  have hb (b : Bond n s) : signProduct (layerSigns b τ) = signProduct (layerSigns b σ) := by
    by_contra h
    apply hK
    simp only [layerSignKernel, hi, ite_true]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [bondKernel, h])
  unfold chainSpin
  rw [prod_sites_eq_bonds_mul_idle (s := s) (fun i => spin (σ i)),
    prod_sites_eq_bonds_mul_idle (s := s) (fun i => spin (τ i))]
  congr 1
  · exact Finset.prod_congr rfl (fun b _ => by
      have h := congrArg spin (hb b).symm
      simpa only [spin_signProduct, layerSigns] using h)
  · exact Finset.prod_congr rfl (fun i _ => congrArg spin ((congrFun hi i).symm))

end

end PC003844

#print axioms PC003844.layerSignKernel_sum
#print axioms PC003844.layerSignKernel_nonneg
#print axioms PC003844.layerSignKernel_balance
#print axioms PC003844.layerSignKernel_preserves_spin

/- Positivity and all-zero entries of the tensor product swap-sector projectors. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker

theorem siteSector_conjTranspose {n q : ℕ} (σ : SignConfig n) :
    (siteSector (q := q) σ).conjTranspose = siteSector σ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, siteSector, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (fun P : PairMatrix (Fin q) => P (copySites a i) (copySites b i))
    (swapSector_conjTranspose (σ i))

theorem siteSector_sq {n q : ℕ} (σ : SignConfig n) :
    (siteSector (q := q) σ) * siteSector σ = siteSector σ := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [siteSector, ← Finset.prod_mul_distrib]
  let e := copySitesEquiv n q
  calc
    _ = ∑ w : Fin n → TwoCopies (Fin q), ∏ i,
          swapSector (σ i) (copySites a i) (w i) * swapSector (σ i) (w i) (copySites b i) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∏ i : Fin n, ∑ w : TwoCopies (Fin q),
          swapSector (σ i) (copySites a i) w * swapSector (σ i) w (copySites b i) :=
      (Fintype.prod_sum (fun (i : Fin n) (w : TwoCopies (Fin q)) =>
        swapSector (σ i) (copySites a i) w * swapSector (σ i) w (copySites b i))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      let P : PairMatrix (Fin q) := swapSector (σ i)
      calc
        _ = (P * P) (copySites a i) (copySites b i) :=
          (Matrix.mul_apply (M := P) (N := P)).symm
        _ = _ := congrArg (fun M : PairMatrix (Fin q) => M (copySites a i) (copySites b i))
          (swapSector_sq (ι := Fin q) (σ i))

theorem siteSector_posSemidef {n q : ℕ} (σ : SignConfig n) :
    (siteSector (q := q) σ).PosSemidef := by
  simpa only [siteSector_conjTranspose, siteSector_sq] using
    Matrix.posSemidef_conjTranspose_mul_self (siteSector (q := q) σ)

def signChoiBlock {n q : ℕ} (τ σ : SignConfig n) : ChoiMatrix (BasisWord n q) :=
  (siteSector τ) ⊗ₖ (siteSector σ).transpose

theorem signChoiBlock_posSemidef {n q : ℕ} (τ σ : SignConfig n) :
    (signChoiBlock (q := q) τ σ).PosSemidef :=
  (siteSector_posSemidef τ).kronecker (siteSector_posSemidef σ).transpose

def allPlus (n : ℕ) : SignConfig n := fun _ => true

theorem siteSector_sameWord {n q : ℕ} (σ : SignConfig n) (z : BasisWord n q) :
    siteSector σ (z, z) (z, z) = if σ = allPlus n then 1 else 0 := by
  have hentry (s : Bool) (x : Fin q) :
      (swapSector s : PairMatrix (Fin q)) (x, x) (x, x) = if s then 1 else 0 := by
    cases s <;> norm_num [swapSector, localSwap, Prod.swap, Matrix.one_apply]
  by_cases h : σ = allPlus n
  · simp [h, siteSector, copySites, allPlus, hentry]
  · rw [ite_eq_right h]
    have hn : ∃ i, σ i ≠ true := not_forall.mp (fun hh => h (funext hh))
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [copySites, hentry, hi])

theorem registered_brickworkChoi_block_entry {n q t : ℕ} (hq : 2 ≤ q) (hn : Even n) (ht : 0 < t)
    (a b i j : TwoCopies (BasisWord n q)) :
    brickworkChoi n q t (a, i) (b, j) =
      ∑ τ : SignConfig n, ∑ σ : SignConfig n,
        (circuitSignTransition n q t τ σ / (siteDimension q τ : ℂ)) *
          signChoiBlock τ σ (a, i) (b, j) := by
  rw [registered_brickworkChoi_signs hq hn ht]
  have hassoc := congrArg (fun M : ChoiMatrix (BasisWord n q) => M (a, b) (i, j))
    (Matrix.mul_assoc (signSynthesis n q) (circuitSignTransition n q t) (signAnalysis n q))
  erw [hassoc]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  change signSynthesis n q (a, b) τ *
      (circuitSignTransition n q t τ σ * signAnalysis n q σ (i, j)) = _
  rw [signSynthesis_eq_sector]
  simp only [signAnalysis, signChoiBlock, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  ring

theorem registered_collision_signReturn {n q t : ℕ} (hq : 2 ≤ q) (hn : Even n) (ht : 0 < t) :
    collisionMoment n q t (by omega) =
      (circuitSignTransition n q t (allPlus n) (allPlus n) / (siteDimension q (allPlus n) : ℂ)).re := by
  let z := zeroWord n q (by omega)
  let x : TwoCopies (BasisWord n q) := (z, z)
  rw [registered_collision_eq_choi]
  change (brickworkChoi n q t (x, x) (x, x)).re = _
  rw [registered_brickworkChoi_block_entry hq hn ht]
  have hblock (τ σ : SignConfig n) :
      signChoiBlock (q := q) τ σ (x, x) (x, x) =
        (if τ = allPlus n then 1 else 0) * (if σ = allPlus n then 1 else 0) := by
    simp only [x, signChoiBlock, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      siteSector_sameWord]
  simp only [hblock]
  rw [Finset.sum_eq_single (allPlus n)]
  · rw [Finset.sum_eq_single (allPlus n)]
    · simp
    · intro σ _ hσ
      simp [hσ]
    · simp
  · intro τ _ hτ
    simp [hτ]
  · simp

end

end PC003844

#print axioms PC003844.siteSector_posSemidef
#print axioms PC003844.signChoiBlock_posSemidef
#print axioms PC003844.siteSector_sameWord
#print axioms PC003844.registered_brickworkChoi_block_entry
#print axioms PC003844.registered_collision_signReturn

/- The global Haar swap sectors are the sums of site sectors of matching parity. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

theorem chainSpin_sq {n : ℕ} (σ : SignConfig n) : chainSpin σ ^ 2 = 1 := by
  simp [chainSpin, ← Finset.prod_pow, spin_sq]

theorem chainSpin_sign {n : ℕ} (σ : SignConfig n) : chainSpin σ = 1 ∨ chainSpin σ = -1 := by
  have h : (chainSpin σ - 1) * (chainSpin σ + 1) = 0 := by nlinarith [chainSpin_sq σ]
  rcases mul_eq_zero.mp h with h | h
  · left
    linarith
  · right
    linarith

private theorem prod_copySites_delta {n q : ℕ} (a b : TwoCopies (BasisWord n q)) :
    (∏ i : Fin n, if copySites a i = copySites b i then (1 : ℂ) else 0) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h]
    have hne : ∃ i, copySites a i ≠ copySites b i := by
      by_contra! he
      exact h ((copySitesEquiv n q).injective (funext he))
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem siteSector_sum_entries {n q : ℕ} (a b : TwoCopies (BasisWord n q)) :
    (∑ σ : SignConfig n, siteSector σ a b) = (1 : PairMatrix (BasisWord n q)) a b := by
  unfold siteSector
  erw [← Fintype.prod_sum (fun (i : Fin n) (s : Bool) => swapSector s (copySites a i) (copySites b i))]
  simp only [Fintype.sum_bool]
  have he (x y : TwoCopies (Fin q)) : swapSector true x y + swapSector false x y =
      (1 : PairMatrix (Fin q)) x y :=
    congrArg (fun M : PairMatrix (Fin q) => M x y) swapSector_add
  simp only [he, Matrix.one_apply]
  exact prod_copySites_delta a b

theorem siteSector_spin_sum_entries {n q : ℕ} (a b : TwoCopies (BasisWord n q)) :
    (∑ σ : SignConfig n, (chainSpin σ : ℂ) * siteSector σ a b) = localSwap a b := by
  simp only [chainSpin, Complex.ofReal_prod, siteSector, ← Finset.prod_mul_distrib]
  erw [← Fintype.prod_sum (fun (i : Fin n) (s : Bool) =>
    (spin s : ℂ) * swapSector s (copySites a i) (copySites b i))]
  simp only [Fintype.sum_bool, spin, Bool.false_eq_true, ite_true, ite_false,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul]
  have he (x y : TwoCopies (Fin q)) :
      (swapSector true : PairMatrix (Fin q)) x y + -(1 : ℂ) * swapSector false x y =
        localSwap x y := by
    simp only [swapSector, ite_true, Bool.false_eq_true, ite_false,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  simp only [he, localSwap]
  exact prod_copySites_delta a b.swap

private theorem chainSpin_indicator {n : ℕ} (η : Bool) (σ : SignConfig n) :
    (if chainSpin σ = spin η then (1 : ℂ) else 0) =
      (1 + (spin η : ℂ) * (chainSpin σ : ℂ)) / 2 := by
  rcases chainSpin_sign σ with hσ | hσ <;>
    cases η <;> norm_num [spin, hσ]

theorem globalSwapSector_eq_site_sum {n q : ℕ} (η : Bool)
    (a b : TwoCopies (BasisWord n q)) :
    swapSector η a b =
      ∑ σ : SignConfig n, if chainSpin σ = spin η then siteSector σ a b else 0 := by
  symm
  calc
    _ = ∑ σ : SignConfig n, ((1 + (spin η : ℂ) * (chainSpin σ : ℂ)) / 2) *
          siteSector σ a b := by
      simp only [← chainSpin_indicator, ite_mul, one_mul, zero_mul]
    _ = ((∑ σ : SignConfig n, siteSector σ a b) +
        (spin η : ℂ) * ∑ σ : SignConfig n, (chainSpin σ : ℂ) * siteSector σ a b) / 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← mul_assoc]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _ := by
      rw [siteSector_sum_entries, siteSector_spin_sum_entries]
      cases η <;>
        simp only [swapSector, spin, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_neg,
          Complex.ofReal_one, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;> ring

theorem globalSwapSector_trace {n q : ℕ} (η : Bool) :
    (swapSector η : PairMatrix (BasisWord n q)).trace =
      (swapDimension ((q : ℝ) ^ n) η : ℂ) := by
  simp only [swapSector_trace, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  cases η <;> simp [swapDimension, spin]

theorem chainSectorDimension {n q : ℕ} (η : Bool) :
    (∑ σ : SignConfig n, if chainSpin σ = spin η then siteDimension q σ else 0) =
      swapDimension ((q : ℝ) ^ n) η := by
  apply Complex.ofReal_injective
  rw [← globalSwapSector_trace]
  simp only [Matrix.trace, Matrix.diag_apply, globalSwapSector_eq_site_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : chainSpin σ = spin η
  · simp only [h, ite_true]
    exact (siteSector_trace (q := q) σ).symm
  · simp [h]

end

end PC003844

#print axioms PC003844.siteSector_sum_entries
#print axioms PC003844.siteSector_spin_sum_entries
#print axioms PC003844.globalSwapSector_eq_site_sum
#print axioms PC003844.chainSectorDimension

/- Coefficients of the registered full-system Haar Choi matrix in the site sectors. -/
namespace PC003844

noncomputable section

open MeasureTheory
open scoped BigOperators Classical Kronecker

def parityDimension {n : ℕ} (q : ℝ) (σ : SignConfig n) : ℝ :=
  q ^ n * (q ^ n + chainSpin σ) / 2

def haarSectorWeight {n : ℕ} (q : ℝ) (τ σ : SignConfig n) : ℝ :=
  if chainSpin τ = chainSpin σ then (parityDimension q σ)⁻¹ else 0

theorem parityDimension_eq_sum {n q : ℕ} (σ : SignConfig n) :
    parityDimension q σ =
      ∑ τ : SignConfig n, if chainSpin τ = chainSpin σ then siteDimension q τ else 0 := by
  rcases chainSpin_sign σ with h | h
  · simpa only [parityDimension, h, swapDimension, spin, ite_true] using
      (chainSectorDimension (n := n) (q := q) true).symm
  · simpa only [parityDimension, h, swapDimension, spin, Bool.false_eq_true, ite_false] using
      (chainSectorDimension (n := n) (q := q) false).symm

theorem registered_haarChoi_block_entry {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (a b i j : TwoCopies (BasisWord n q)) :
    haarChoi n q (a, i) (b, j) =
      ∑ τ : SignConfig n, ∑ σ : SignConfig n,
        (haarSectorWeight q τ σ : ℂ) * signChoiBlock τ σ (a, i) (b, j) := by
  let x : BasisWord n q := fun _ => ⟨0, by omega⟩
  let y : BasisWord n q := fun _ => ⟨1, by omega⟩
  have hxy : x ≠ y := fun h => zero_ne_one (congrArg (fun z => (z ⟨0, hn⟩).val) h)
  change (∫ U : UnitaryOn (BasisWord n q), twoCopyChoi U.val (a, i) (b, j)
    ∂unitaryHaar (BasisWord n q)) = _
  rw [haarChoi_entry_swapSectors hxy]
  let F (η : Bool) (τ : SignConfig n) :=
    if chainSpin τ = spin η then siteSector τ a b else 0
  let G (η : Bool) (σ : SignConfig n) :=
    if chainSpin σ = spin η then siteSector σ j i else 0
  calc
    _ = ∑ η : Bool, ((∑ τ : SignConfig n, F η τ) * ∑ σ : SignConfig n, G η σ) /
          (swapDimension ((q : ℝ) ^ n) η : ℂ) := by
      simp only [F, G, globalSwapSector_eq_site_sum, globalSwapSector_trace]
    _ = ∑ τ : SignConfig n, ∑ σ : SignConfig n, ∑ η : Bool,
          F η τ * G η σ / (swapDimension ((q : ℝ) ^ n) η : ℂ) := by
      have hprod (η : Bool) :
          ((∑ τ : SignConfig n, F η τ) * ∑ σ : SignConfig n, G η σ) /
            (swapDimension ((q : ℝ) ^ n) η : ℂ) =
          ∑ τ : SignConfig n, ∑ σ : SignConfig n,
            F η τ * G η σ / (swapDimension ((q : ℝ) ^ n) η : ℂ) := by
        simp only [Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro τ _
        simp only [Finset.mul_sum, Finset.sum_div]
      simp_rw [hprod]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro τ _
      apply Finset.sum_congr rfl
      intro σ _
      have hp : (1 : ℝ) ≠ -1 := by norm_num
      rcases chainSpin_sign τ with hτ | hτ <;> rcases chainSpin_sign σ with hσ | hσ <;>
        simp only [Fintype.sum_bool, F, G, signChoiBlock, Matrix.kroneckerMap_apply,
          Matrix.transpose_apply, haarSectorWeight, parityDimension, swapDimension, spin,
          hτ, hσ, hp, Ne.symm hp, Bool.false_eq_true, ite_true, ite_false,
          div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_zero, zero_mul, mul_zero, zero_add,
          add_zero, mul_comm]

theorem haarCollision_eq_parityDimension (n q : ℕ) :
    haarCollision n q = (parityDimension q (allPlus n))⁻¹ := by
  simp only [haarCollision, parityDimension, chainSpin, allPlus, spin, ite_true,
    Finset.prod_const_one, Nat.cast_pow]
  rw [inv_div]

end

end PC003844

#print axioms PC003844.parityDimension_eq_sum
#print axioms PC003844.registered_haarChoi_block_entry
#print axioms PC003844.haarCollision_eq_parityDimension

/- Cumulative parity gives the spin coordinates of the open chain. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

abbrev SpinPath (n : ℕ) := Fin (n + 1) → Bool

abbrev SpinBridge (n : ℕ) (η : Bool) :=
  {x : SpinPath n // x 0 = true ∧ x (Fin.last n) = η}

def multiplySign (a b : Bool) : Bool := signProduct (a, b)

@[simp] theorem multiplySign_true_left (a : Bool) : multiplySign true a = a := by
  cases a <;> decide

@[simp] theorem multiplySign_cancel (a b : Bool) : multiplySign a (multiplySign a b) = b := by
  cases a <;> cases b <;> decide

theorem multiplySign_assoc (a b c : Bool) :
    multiplySign (multiplySign a b) c = multiplySign a (multiplySign b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem spin_multiplySign (a b : Bool) : spin (multiplySign a b) = spin a * spin b :=
  spin_signProduct (a, b)

theorem spin_injective : Function.Injective spin := by
  intro a b hab
  cases a <;> cases b <;> norm_num [spin] at *

/-- The parity of the first k links, extended by its boundary value for k above n. -/
def prefixParity {n : ℕ} (σ : SignConfig n) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if h : k < n then multiplySign (prefixParity σ k) (σ ⟨k, h⟩) else prefixParity σ k

@[simp] theorem prefixParity_zero {n : ℕ} (σ : SignConfig n) : prefixParity σ 0 = true := rfl

theorem prefixParity_succ {n : ℕ} (σ : SignConfig n) (k : Fin n) :
    prefixParity σ (k.val + 1) = multiplySign (prefixParity σ k.val) (σ k) := by
  obtain ⟨k, hk⟩ := k
  simp only [prefixParity, dite_eq_left hk]

def parityPath {n : ℕ} (σ : SignConfig n) : SpinPath n :=
  fun i => prefixParity σ i.val

def pathLinks {n : ℕ} (x : SpinPath n) : SignConfig n :=
  fun i => multiplySign (x i.castSucc) (x i.succ)

@[simp] theorem parityPath_zero {n : ℕ} (σ : SignConfig n) : parityPath σ 0 = true := rfl

theorem parityPath_succ {n : ℕ} (σ : SignConfig n) (i : Fin n) :
    parityPath σ i.succ = multiplySign (parityPath σ i.castSucc) (σ i) :=
  prefixParity_succ σ i

@[simp] theorem pathLinks_parityPath {n : ℕ} (σ : SignConfig n) :
    pathLinks (parityPath σ) = σ := by
  funext i
  rw [pathLinks, parityPath_succ, multiplySign_cancel]

theorem parityPath_pathLinks {n : ℕ} (x : SpinPath n) (h₀ : x 0 = true) :
    parityPath (pathLinks x) = x := by
  funext i
  refine Fin.induction ?_ (fun j hj => ?_) i
  · exact h₀.symm
  · rw [parityPath_succ, hj, pathLinks, multiplySign_cancel]

private def extendedLink {n : ℕ} (σ : SignConfig n) (i : ℕ) : Bool :=
  if hi : i < n then σ ⟨i, hi⟩ else true

private theorem spin_prefixParity_eq_product {n : ℕ} (σ : SignConfig n) (k : ℕ) (hk : k ≤ n) :
    spin (prefixParity σ k) = ∏ i ∈ Finset.range k, spin (extendedLink σ i) := by
  induction k with
  | zero => simp [spin]
  | succ k ih =>
    have hk' : k < n := by omega
    rw [Finset.prod_range_succ, ← ih (by omega), prefixParity_succ σ (⟨k, hk'⟩ : Fin n),
      spin_multiplySign]
    simp [extendedLink, hk']

theorem spin_end_parityPath {n : ℕ} (σ : SignConfig n) :
    spin (parityPath σ (Fin.last n)) = chainSpin σ := by
  change spin (prefixParity σ n) = _
  rw [spin_prefixParity_eq_product σ n le_rfl]
  unfold chainSpin
  exact (Fin.prod_univ_eq_prod_range (fun i => spin (extendedLink σ i)) n).symm.trans
    (Finset.prod_congr rfl fun i _ => by simp [extendedLink, i.isLt])

def parityBridgeEquiv (n : ℕ) (η : Bool) :
    {σ : SignConfig n // chainSpin σ = spin η} ≃ SpinBridge n η where
  toFun σ := ⟨parityPath σ.val, parityPath_zero σ.val,
    spin_injective ((spin_end_parityPath σ.val).trans σ.property)⟩
  invFun x := ⟨pathLinks x.val, by
    rw [← spin_end_parityPath, parityPath_pathLinks x.val x.property.1, x.property.2]⟩
  left_inv σ := Subtype.ext (pathLinks_parityPath σ.val)
  right_inv x := Subtype.ext (parityPath_pathLinks x.val x.property.1)

end

end PC003844

#print axioms PC003844.pathLinks_parityPath
#print axioms PC003844.spin_end_parityPath
#print axioms PC003844.parityBridgeEquiv

/- Characterization of the fixed spins of a layer in the cumulative parity coordinates. -/
namespace PC003844

noncomputable section

open scoped Classical

/-- A bond update resamples the vertex between the two links of that bond. -/
def updatedVertex {n : ℕ} (s : ℕ) (j : Fin (n + 1)) : Prop :=
  ∃ b : Bond n s, j = b.val.succ

theorem updatedVertex_iff {n s : ℕ} (j : Fin (n + 1)) :
    updatedVertex s j ↔ 0 < j.val ∧ j.val < n ∧ (j.val - 1) % 2 = s % 2 := by
  constructor
  · rintro ⟨b, rfl⟩
    have hb := b.property
    change 0 < b.val.val + 1 ∧ b.val.val + 1 < n ∧ (b.val.val + 1 - 1) % 2 = s % 2
    omega
  · rintro ⟨h₀, hn, hp⟩
    let b : Bond n s := ⟨⟨j.val - 1, by omega⟩, by dsimp; omega, hp⟩
    exact ⟨b, Fin.ext (by change j.val = j.val - 1 + 1; omega)⟩

theorem bond_left_not_updated {n s : ℕ} (b : Bond n s) :
    ¬updatedVertex s b.val.castSucc := by
  rw [updatedVertex_iff]
  have hp := b.property.2
  change ¬(0 < b.val.val ∧ b.val.val < n ∧ (b.val.val - 1) % 2 = s % 2)
  omega

theorem bond_right_not_updated {n s : ℕ} (b : Bond n s) :
    ¬updatedVertex s (rightSite b).succ := by
  rw [updatedVertex_iff]
  have hp := b.property.2
  change ¬(0 < b.val.val + 1 + 1 ∧ b.val.val + 1 + 1 < n ∧
    (b.val.val + 1 + 1 - 1) % 2 = s % 2)
  omega

theorem idle_link_iff {n s : ℕ} (i : Fin n) :
    i ∉ Set.range (bondEndpoint (n := n) (s := s)) ↔
      ¬updatedVertex s i.castSucc ∧ ¬updatedVertex s i.succ := by
  rw [mem_idle_iff]
  constructor
  · intro h
    constructor
    · rintro ⟨b, hb⟩
      have hv := congrArg (fun j : Fin (n + 1) => j.val) hb
      exact (h b).2 (Fin.ext hv)
    · rintro ⟨b, hb⟩
      exact (h b).1 (Fin.succ_injective _ hb)
  · rintro ⟨hl, hr⟩ b
    refine ⟨fun h => hr ⟨b, congrArg Fin.succ h⟩, fun h => hl ⟨b, ?_⟩⟩
    exact (congrArg Fin.castSucc h).trans rfl

theorem linkPair_product_eq_path {n s : ℕ} (b : Bond n s) (x : SpinPath n) :
    signProduct (layerSigns b (pathLinks x)) =
      multiplySign (x b.val.castSucc) (x (rightSite b).succ) := by
  change multiplySign (multiplySign (x b.val.castSucc) (x b.val.succ))
    (multiplySign (x b.val.succ) (x (rightSite b).succ)) = _
  rw [multiplySign_assoc, multiplySign_cancel]

theorem parityPath_after_bond {n s : ℕ} (σ : SignConfig n) (b : Bond n s) :
    parityPath σ (rightSite b).succ =
      multiplySign (parityPath σ b.val.castSucc) (signProduct (layerSigns b σ)) := by
  rw [parityPath_succ]
  change multiplySign (parityPath σ b.val.succ) (σ (rightSite b)) = _
  rw [parityPath_succ, multiplySign_assoc]
  rfl

theorem parityPath_exterior_eq_iff {n s : ℕ} (σ τ : SignConfig n) :
    (∀ j : Fin (n + 1), ¬updatedVertex s j → parityPath σ j = parityPath τ j) ↔
      layerIdleSigns (s := s) τ = layerIdleSigns σ ∧
        ∀ b : Bond n s, signProduct (layerSigns b τ) = signProduct (layerSigns b σ) := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := (idle_link_iff i.val).mp i.property
      change τ i.val = σ i.val
      rw [← pathLinks_parityPath τ, ← pathLinks_parityPath σ]
      simp only [pathLinks, h _ hi.1, h _ hi.2]
    · intro b
      rw [← pathLinks_parityPath τ, ← pathLinks_parityPath σ]
      simp only [linkPair_product_eq_path, h _ (bond_left_not_updated b),
        h _ (bond_right_not_updated b)]
  · rintro ⟨hidle, hbond⟩ j hj
    have step (k : ℕ) : ∀ hk : k < n + 1, ¬updatedVertex s (⟨k, hk⟩ : Fin (n + 1)) →
        parityPath σ ⟨k, hk⟩ = parityPath τ ⟨k, hk⟩ := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk hupdate
        cases k with
        | zero => rfl
        | succ l =>
          let i : Fin n := ⟨l, by omega⟩
          change ¬updatedVertex s i.succ at hupdate
          change parityPath σ i.succ = parityPath τ i.succ
          by_cases hmid : updatedVertex s i.castSucc
          · obtain ⟨b, hb⟩ := hmid
            have hbv := congrArg Fin.val hb
            change l = b.val.val + 1 at hbv
            have hend : i.succ = (rightSite b).succ := Fin.ext (by
              change l + 1 = b.val.val + 1 + 1
              omega)
            have hleft : parityPath σ b.val.castSucc = parityPath τ b.val.castSucc :=
              ih b.val.val (by omega) b.val.castSucc.isLt (bond_left_not_updated b)
            rw [hend]
            simp only [parityPath_after_bond, hleft, hbond b]
          · have hi := (idle_link_iff i).mpr ⟨hmid, hupdate⟩
            have hlink : τ i = σ i := congrFun hidle ⟨i, hi⟩
            have hprev : parityPath σ i.castSucc = parityPath τ i.castSucc :=
              ih l (Nat.lt_succ_self l) i.castSucc.isLt hmid
            simp only [parityPath_succ, hprev, hlink]
    exact step j.val j.isLt hj

end

end PC003844

#print axioms PC003844.updatedVertex_iff
#print axioms PC003844.idle_link_iff
#print axioms PC003844.parityPath_exterior_eq_iff

/- The circuit sign kernel in fixed-endpoint Ising coordinates. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

def spinLayerKernel {n : ℕ} (r : ℝ) (s : ℕ) (x y : SpinPath n) : ℝ :=
  if ∀ j, ¬updatedVertex s j → x j = y j then
    ∏ b : Bond n s, heatBath r (x b.val.castSucc) (x (rightSite b).succ) (y b.val.succ)
  else 0

private theorem bondKernel_pathLinks_of_match {n s : ℕ} {q : ℝ} (hq : q ≠ 0)
    (b : Bond n s) (x y : SpinPath n)
    (h : signProduct (layerSigns b (pathLinks y)) = signProduct (layerSigns b (pathLinks x))) :
    bondKernel q (layerSigns b (pathLinks x)) (layerSigns b (pathLinks y)) =
      heatBath (1 / q) (y b.val.castSucc) (y (rightSite b).succ) (y b.val.succ) := by
  unfold bondKernel
  rw [ite_eq_left h, ← h, linkPair_product_eq_path]
  exact bondSwapResampling_eq_heatBath hq _ _ _

theorem layerSignKernel_eq_spinLayerKernel {n s : ℕ} {q : ℝ} (hq : q ≠ 0)
    (σ τ : SignConfig n) :
    layerSignKernel q s σ τ = spinLayerKernel (1 / q) s (parityPath σ) (parityPath τ) := by
  unfold spinLayerKernel
  by_cases h : ∀ j : Fin (n + 1), ¬updatedVertex s j → parityPath σ j = parityPath τ j
  · obtain ⟨hi, hb⟩ := (parityPath_exterior_eq_iff σ τ).mp h
    rw [ite_eq_left h, layerSignKernel, ite_eq_left hi]
    apply Finset.prod_congr rfl
    intro b _
    have hs : signProduct (layerSigns b (pathLinks (parityPath τ))) =
        signProduct (layerSigns b (pathLinks (parityPath σ))) := by
      simpa only [pathLinks_parityPath] using hb b
    simpa only [pathLinks_parityPath, h _ (bond_left_not_updated b),
      h _ (bond_right_not_updated b)] using
      (bondKernel_pathLinks_of_match hq b (parityPath σ) (parityPath τ) hs)
  · rw [ite_eq_right h]
    by_cases hi : layerIdleSigns (s := s) τ = layerIdleSigns σ
    · rw [layerSignKernel, ite_eq_left hi]
      have hbad : ∃ b : Bond n s,
          signProduct (layerSigns b τ) ≠ signProduct (layerSigns b σ) :=
        not_forall.mp (fun he => h ((parityPath_exterior_eq_iff σ τ).mpr ⟨hi, he⟩))
      obtain ⟨b, hb⟩ := hbad
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [bondKernel, hb])
    · simp [layerSignKernel, hi]

theorem spinLayerKernel_eq_linkKernel {n s : ℕ} {q : ℝ} (hq : q ≠ 0)
    (x y : SpinPath n) (hx : x 0 = true) (hy : y 0 = true) :
    spinLayerKernel (1 / q) s x y = layerSignKernel q s (pathLinks x) (pathLinks y) := by
  symm
  rw [layerSignKernel_eq_spinLayerKernel hq, parityPath_pathLinks x hx, parityPath_pathLinks y hy]

def spinBridgeWeight {n : ℕ} {η : Bool} (r : ℝ) (x : SpinBridge n η) : ℝ :=
  (∏ i : Fin n, edgeStep r (x.val i.castSucc) (x.val i.succ)) / edgeStep (r ^ n) true η

theorem siteDimension_path_product {n : ℕ} {q : ℝ} (hq : q ≠ 0) (σ : SignConfig n) :
    siteDimension q σ =
      (q ^ 2) ^ n * ∏ i : Fin n, edgeStep (1 / q) (parityPath σ i.castSucc) (parityPath σ i.succ) := by
  unfold siteDimension
  calc
    _ = ∏ i : Fin n, q ^ 2 * edgeStep (1 / q) (parityPath σ i.castSucc) (parityPath σ i.succ) := by
      apply Finset.prod_congr rfl
      intro i _
      have hi := congrFun (pathLinks_parityPath σ) i
      change (parityPath σ i.castSucc == parityPath σ i.succ) = σ i at hi
      rw [← hi]
      exact swapDimension_eq_edgeStep hq _ _
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem endpointDimension_path_weight {n : ℕ} {q : ℝ} (hq : q ≠ 0) (η : Bool) :
    swapDimension (q ^ n) η = (q ^ 2) ^ n * edgeStep ((1 / q) ^ n) true η := by
  have h := swapDimension_eq_edgeStep (pow_ne_zero n hq) true η
  rw [show (true == η) = η from multiplySign_true_left η] at h
  rw [h, ← one_div_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]

theorem spinBridgeWeight_eq_dimension {n : ℕ} {η : Bool} {q : ℝ} (hq : q ≠ 0)
    (x : SpinBridge n η) :
    spinBridgeWeight (1 / q) x = siteDimension q (pathLinks x.val) / swapDimension (q ^ n) η := by
  rw [siteDimension_path_product hq, parityPath_pathLinks x.val x.property.1,
    endpointDimension_path_weight hq]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hq))).symm

theorem spinBridgeWeight_pos {n : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1)
    (hn : 0 < n) (x : SpinBridge n η) : 0 < spinBridgeWeight r x := by
  have hp : |r ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) hr (Nat.ne_of_gt hn)
  exact div_pos (Finset.prod_pos (fun _ _ => edgeStep_pos hr _ _)) (edgeStep_pos hp _ _)

theorem spinBridgeKernel_balance {n s : ℕ} {η : Bool} {q : ℝ} (hq : q ≠ 0)
    (x y : SpinBridge n η) :
    spinBridgeWeight (1 / q) x * spinLayerKernel (1 / q) s x.val y.val =
      spinBridgeWeight (1 / q) y * spinLayerKernel (1 / q) s y.val x.val := by
  simp only [spinBridgeWeight_eq_dimension hq,
    spinLayerKernel_eq_linkKernel hq _ _ x.property.1 y.property.1,
    spinLayerKernel_eq_linkKernel hq _ _ y.property.1 x.property.1, div_mul_eq_mul_div,
    layerSignKernel_balance q s (pathLinks x.val) (pathLinks y.val)]

end

end PC003844

#print axioms PC003844.layerSignKernel_eq_spinLayerKernel
#print axioms PC003844.spinBridgeWeight_eq_dimension
#print axioms PC003844.spinBridgeWeight_pos
#print axioms PC003844.spinBridgeKernel_balance

/- Product conditional expectation for one checkerboard update. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

def sameExterior {n : ℕ} (s : ℕ) (x y : SpinPath n) : Prop :=
  ∀ j, ¬updatedVertex s j → x j = y j

def fillMidpoints {n : ℕ} (s : ℕ) (x : SpinPath n) (v : Bond n s → Bool) : SpinPath n :=
  fun j => if h : updatedVertex s j then v (Classical.choose h) else x j

theorem fillMidpoints_fixed {n s : ℕ} (x : SpinPath n) (v : Bond n s → Bool)
    (j : Fin (n + 1)) (h : ¬updatedVertex s j) : fillMidpoints s x v j = x j := by
  simp only [fillMidpoints, dite_eq_right h]

theorem fillMidpoints_bond {n s : ℕ} (x : SpinPath n) (v : Bond n s → Bool)
    (b : Bond n s) : fillMidpoints s x v b.val.succ = v b := by
  let h : updatedVertex s b.val.succ := ⟨b, rfl⟩
  simp only [fillMidpoints, dite_eq_left h]
  congr 1
  exact Subtype.ext ((Fin.succ_injective _) (Classical.choose_spec h)).symm

theorem updatedVertex_ne_zero {n s : ℕ} : ¬updatedVertex s (0 : Fin (n + 1)) := by
  simp [updatedVertex_iff]

theorem updatedVertex_ne_last {n s : ℕ} : ¬updatedVertex s (Fin.last n) := by
  simp [updatedVertex_iff]

def fillBridgeMidpoints {n : ℕ} {η : Bool} (s : ℕ) (x : SpinBridge n η)
    (v : Bond n s → Bool) : SpinBridge n η :=
  ⟨fillMidpoints s x.val v, (fillMidpoints_fixed _ _ _ updatedVertex_ne_zero).trans x.property.1,
    (fillMidpoints_fixed _ _ _ updatedVertex_ne_last).trans x.property.2⟩

def bridgeMidpointsEquiv {n : ℕ} {η : Bool} (s : ℕ) (x : SpinBridge n η) :
    {y : SpinBridge n η // sameExterior s x.val y.val} ≃ (Bond n s → Bool) where
  toFun y b := y.val.val b.val.succ
  invFun v := ⟨fillBridgeMidpoints s x v, fun j hj => (fillMidpoints_fixed x.val v j hj).symm⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change fillMidpoints s x.val (fun b => y.val.val b.val.succ) j = y.val.val j
    by_cases h : updatedVertex s j
    · obtain ⟨b, rfl⟩ := h
      exact fillMidpoints_bond _ _ _
    · rw [fillMidpoints_fixed _ _ _ h]
      exact y.property j h
  right_inv v := funext fun b => fillMidpoints_bond x.val v b

/-- A checkerboard update acts by averaging a function over the resampled spins. -/
def spinLayerApply {n : ℕ} {η : Bool} (r : ℝ) (s : ℕ)
    (f : SpinBridge n η → ℝ) (x : SpinBridge n η) : ℝ :=
  ∑ y, spinLayerKernel r s x.val y.val * f y

theorem spinLayerApply_product {n : ℕ} {η : Bool} (r : ℝ) (s : ℕ)
    (f : SpinBridge n η → ℝ) (x : SpinBridge n η) :
    spinLayerApply r s f x =
      ∑ v : Bond n s → Bool,
        (∏ b : Bond n s, heatBath r (x.val b.val.castSucc) (x.val (rightSite b).succ) (v b)) *
          f (fillBridgeMidpoints s x v) := by
  let p (y : SpinBridge n η) := sameExterior s x.val y.val
  let g (y : SpinBridge n η) := spinLayerKernel r s x.val y.val * f y
  have hz : (∑ y : {y : SpinBridge n η // ¬p y}, g y.val) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    have h := y.property
    change ¬(∀ j, ¬updatedVertex s j → x.val j = y.val.val j) at h
    simp only [g, spinLayerKernel, h, ite_false, zero_mul]
  change (∑ y, g y) = _
  rw [← Fintype.sum_subtype_add_sum_subtype p g, hz, add_zero]
  apply Fintype.sum_equiv (bridgeMidpointsEquiv s x)
  intro y
  have hy := y.property
  change (∀ j, ¬updatedVertex s j → x.val j = y.val.val j) at hy
  have hf : fillBridgeMidpoints s x (bridgeMidpointsEquiv s x y) = y.val :=
    congrArg Subtype.val ((bridgeMidpointsEquiv s x).symm_apply_apply y)
  rw [hf]
  simp only [g, spinLayerKernel]
  rw [ite_eq_left hy]
  rfl

theorem heatBath_pos {r : ℝ} (hr : |r| < 1) (a b c : Bool) : 0 < heatBath r a b c := by
  have h₂ : |r ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) hr (by decide)
  exact div_pos (mul_pos (edgeStep_pos hr _ _) (edgeStep_pos hr _ _)) (edgeStep_pos h₂ _ _)

theorem heatBath_sum {r : ℝ} (hr : |r| < 1) (a b : Bool) : ∑ c, heatBath r a b c = 1 := by
  have h₂ : |r ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) hr (by decide)
  unfold heatBath
  rw [← Finset.sum_div, edgeStep_comp, ← pow_two, div_self (edgeStep_pos h₂ _ _).ne']

theorem spinLayerKernel_sum {n : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1)
    (s : ℕ) (x : SpinBridge n η) : ∑ y : SpinBridge n η, spinLayerKernel r s x.val y.val = 1 := by
  have h := spinLayerApply_product r s (fun _ => 1) x
  simp only [spinLayerApply, mul_one] at h
  rw [h, ← Fintype.prod_sum (fun b c => heatBath r (x.val b.val.castSucc) (x.val (rightSite b).succ) c)]
  simp only [heatBath_sum hr, Finset.prod_const_one]

theorem spinLayerKernel_fixed_rows {n : ℕ} (r : ℝ) (s : ℕ) {x z : SpinPath n}
    (h : sameExterior s x z) (y : SpinPath n) :
    spinLayerKernel r s x y = spinLayerKernel r s z y := by
  by_cases hx : sameExterior s x y
  · have hz : sameExterior s z y := fun j hj => (h j hj).symm.trans (hx j hj)
    unfold sameExterior at hx hz
    unfold spinLayerKernel
    rw [ite_eq_left hx, ite_eq_left hz]
    apply Finset.prod_congr rfl
    intro b _
    rw [h _ (bond_left_not_updated b), h _ (bond_right_not_updated b)]
  · have hz : ¬sameExterior s z y :=
      fun hy => hx (fun j hj => (h j hj).trans (hy j hj))
    exact (ite_eq_right hx).trans (ite_eq_right hz).symm

theorem spinLayerApply_fixed {n : ℕ} {η : Bool} {r : ℝ} {s : ℕ}
    (f : SpinBridge n η → ℝ) {x y : SpinBridge n η} (h : sameExterior s x.val y.val) :
    spinLayerApply r s f x = spinLayerApply r s f y := by
  unfold spinLayerApply
  simp only [spinLayerKernel_fixed_rows r s h]

theorem spinLayerApply_idempotent {n : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1)
    (s : ℕ) (f : SpinBridge n η → ℝ) (x : SpinBridge n η) :
    spinLayerApply r s (spinLayerApply r s f) x = spinLayerApply r s f x := by
  calc
    _ = ∑ y : SpinBridge n η, spinLayerKernel r s x.val y.val * spinLayerApply r s f x := by
      unfold spinLayerApply
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : sameExterior s x.val y.val
      · exact congrArg (spinLayerKernel r s x.val y.val * ·) (spinLayerApply_fixed f h).symm
      · have hz : spinLayerKernel r s x.val y.val = 0 := ite_eq_right h
        simp only [hz, zero_mul]
    _ = _ := by rw [← Finset.sum_mul, spinLayerKernel_sum hr, one_mul]

private theorem product_expectation_at {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → A → ℝ) (hp : ∀ i, ∑ u, p i u = 1) (b : I) (g : A → ℝ) :
    (∑ v : I → A, (∏ i, p i (v i)) * g (v b)) = ∑ u, p b u * g u := by
  let P (i : I) (u : A) := p i u * (if i = b then g u else 1)
  have hv (v : I → A) : (∏ i, if i = b then g (v i) else (1 : ℝ)) = g (v b) := by
    rw [Finset.prod_eq_single b]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  calc
    _ = ∑ v : I → A, ∏ i, P i (v i) := by
      simp only [P, Finset.prod_mul_distrib, hv]
    _ = ∏ i, ∑ u, P i u := (Fintype.prod_sum P).symm
    _ = _ := by
      rw [Finset.prod_eq_single b]
      · simp [P]
      · intro i _ hi
        simpa only [P, hi, ite_false, mul_one] using hp i
      · simp

theorem spinLayerApply_spin_updated {n s : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1)
    (x : SpinBridge n η) (b : Bond n s) :
    spinLayerApply r s (fun y : SpinBridge n η => spin (y.val b.val.succ)) x =
      r / (1 + r ^ 2) * (spin (x.val b.val.castSucc) + spin (x.val (rightSite b).succ)) := by
  rw [spinLayerApply_product]
  simp only [fillBridgeMidpoints, fillMidpoints_bond]
  let p (a : Bond n s) (c : Bool) := heatBath r (x.val a.val.castSucc) (x.val (rightSite a).succ) c
  have hp (a : Bond n s) : ∑ c : Bool, p a c = 1 :=
    heatBath_sum hr (x.val a.val.castSucc) (x.val (rightSite a).succ)
  calc
    _ = ∑ c, p b c * spin c := product_expectation_at p hp b spin
    _ = _ := heatBath_mean hr (x.val b.val.castSucc) (x.val (rightSite b).succ)

theorem spinLayerApply_spin_fixed {n s : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1)
    (x : SpinBridge n η) (j : Fin (n + 1)) (hj : ¬updatedVertex s j) :
    spinLayerApply r s (fun y : SpinBridge n η => spin (y.val j)) x = spin (x.val j) := by
  rw [spinLayerApply_product]
  simp only [fillBridgeMidpoints, fillMidpoints_fixed _ _ _ hj]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun b c =>
    heatBath r (x.val b.val.castSucc) (x.val (rightSite b).succ) c)]
  simp only [heatBath_sum hr, Finset.prod_const_one, one_mul]

end

end PC003844

#print axioms PC003844.bridgeMidpointsEquiv
#print axioms PC003844.spinLayerApply_product
#print axioms PC003844.spinLayerKernel_sum
#print axioms PC003844.spinLayerApply_idempotent
#print axioms PC003844.spinLayerApply_spin_updated
#print axioms PC003844.spinLayerApply_spin_fixed

/- Transport the full registered sign circuit to a fixed-endpoint Ising chain. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

def spinBridgeStep {n : ℕ} {η : Bool} (r : ℝ) (s : ℕ) :
    Matrix (SpinBridge n η) (SpinBridge n η) ℝ :=
  fun y x => spinLayerKernel r s x.val y.val

/-- The row index is the final state, and the column index is the initial state. -/
def spinBridgeCircuit (n : ℕ) (η : Bool) (r : ℝ) (t : ℕ) :
    Matrix (SpinBridge n η) (SpinBridge n η) ℝ :=
  orderedLayerProduct (fun s : Fin t => spinBridgeStep r s.val)

theorem spin_pathLinks_end {n : ℕ} {η : Bool} (x : SpinBridge n η) :
    chainSpin (pathLinks x.val) = spin η :=
  ((parityBridgeEquiv n η).symm x).property

private def restrictBridge {n : ℕ} {η : Bool} (A : Matrix (SignConfig n) (SignConfig n) ℂ) :
    Matrix (SpinBridge n η) (SpinBridge n η) ℂ :=
  fun y x => A (pathLinks y.val) (pathLinks x.val)

private theorem restrictBridge_one (n : ℕ) (η : Bool) :
    restrictBridge (η := η) (1 : Matrix (SignConfig n) (SignConfig n) ℂ) = 1 := by
  ext y x
  have he : pathLinks y.val = pathLinks x.val ↔ y = x :=
    ⟨fun h => (parityBridgeEquiv n η).symm.injective (Subtype.ext h), fun h => h ▸ rfl⟩
  simp only [restrictBridge, Matrix.one_apply, he]

private theorem restrictBridge_signTransition_mul {n q s : ℕ} {η : Bool} (hq : q ≠ 0)
    (A : Matrix (SignConfig n) (SignConfig n) ℂ) :
    restrictBridge (η := η) (signTransition q s * A) =
      (spinBridgeStep (n := n) (η := η) (1 / (q : ℝ)) s).map (algebraMap ℝ ℂ) * restrictBridge A := by
  ext y x
  simp only [restrictBridge, Matrix.mul_apply]
  let p (z : SignConfig n) := chainSpin z = spin η
  let f (z : SignConfig n) := signTransition q s (pathLinks y.val) z * A z (pathLinks x.val)
  have hz : (∑ z : {z : SignConfig n // ¬p z}, f z.val) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    have hz : layerSignKernel q s z.val (pathLinks y.val) = 0 := by
      by_contra! h
      exact z.property ((layerSignKernel_preserves_spin h).trans (spin_pathLinks_end y))
    simp [f, signTransition, hz]
  calc
    _ = ∑ z : {z : SignConfig n // p z}, f z.val := by
      change (∑ z, f z) = _
      rw [← Fintype.sum_subtype_add_sum_subtype p f, hz, add_zero]
    _ = ∑ z : SpinBridge n η, f (pathLinks z.val) := by
      exact Fintype.sum_equiv (parityBridgeEquiv n η) _ _ fun z =>
        (congrArg f (pathLinks_parityPath z.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [f, signTransition, Matrix.map_apply, spinBridgeStep]
      rw [spinLayerKernel_eq_linkKernel (q := (q : ℝ)) (by exact_mod_cast hq) _ _
        z.property.1 y.property.1]
      rfl

private theorem restrictBridge_fold {n q t : ℕ} {η : Bool} (hq : q ≠ 0)
    (l : List (Fin t)) (A : Matrix (SignConfig n) (SignConfig n) ℂ)
    (B : Matrix (SpinBridge n η) (SpinBridge n η) ℝ)
    (hAB : restrictBridge A = B.map (algebraMap ℝ ℂ)) :
    restrictBridge (l.foldl (fun acc s => signTransition q s.val * acc) A) =
      (l.foldl (fun acc (s : Fin t) => spinBridgeStep (1 / (q : ℝ)) s.val * acc) B).map
        (algebraMap ℝ ℂ) := by
  induction l generalizing A B with
  | nil => exact hAB
  | cons s l ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [restrictBridge_signTransition_mul hq, hAB, Matrix.map_mul]

theorem circuitSignTransition_eq_spinBridgeCircuit {n q t : ℕ} {η : Bool} (hq : q ≠ 0)
    (x y : SpinBridge n η) :
    circuitSignTransition n q t (pathLinks y.val) (pathLinks x.val) =
      (spinBridgeCircuit n η (1 / (q : ℝ)) t y x : ℂ) := by
  change restrictBridge (circuitSignTransition n q t) y x = _
  unfold circuitSignTransition spinBridgeCircuit orderedLayerProduct
  have H : restrictBridge (η := η) (1 : Matrix (SignConfig n) (SignConfig n) ℂ) =
      (1 : Matrix (SpinBridge n η) (SpinBridge n η) ℝ).map (algebraMap ℝ ℂ) := by
    rw [restrictBridge_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have he := restrictBridge_fold hq (List.finRange t) 1 1 H
  exact congrArg (fun M : Matrix (SpinBridge n η) (SpinBridge n η) ℂ => M y x) he

theorem circuitSignTransition_zero_cross_sector {n q t : ℕ} (τ σ : SignConfig n)
    (h : chainSpin τ ≠ chainSpin σ) : circuitSignTransition n q t τ σ = 0 := by
  have fold (l : List (Fin t)) (A : Matrix (SignConfig n) (SignConfig n) ℂ)
      (hA : ∀ x y, chainSpin x ≠ chainSpin y → A x y = 0) :
      ∀ x y, chainSpin x ≠ chainSpin y →
        l.foldl (fun acc s => signTransition q s.val * acc) A x y = 0 := by
    induction l generalizing A with
    | nil => exact hA
    | cons s l ih =>
      simp only [List.foldl_cons]
      apply ih
      intro x y hxy
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : chainSpin x = chainSpin z
      · rw [hA z y (h ▸ hxy), mul_zero]
      · have hz : layerSignKernel q s.val z x = 0 := by
          by_contra! hnz
          exact h (layerSignKernel_preserves_spin hnz).symm
        simp [signTransition, hz]
  exact fold _ 1 (fun x y hxy => Matrix.one_apply_ne (fun h => hxy (congrArg chainSpin h))) τ σ h

def allPlusBridge (n : ℕ) : SpinBridge n true :=
  ⟨fun _ => true, rfl, rfl⟩

@[simp] theorem pathLinks_allPlusBridge (n : ℕ) :
    pathLinks (allPlusBridge n).val = allPlus n := rfl

theorem registered_collision_ratio_eq_bridge {n q t : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (he : Even n) (ht : 0 < t) :
    collisionMoment n q t (by omega) / haarCollision n q =
      spinBridgeCircuit n true (1 / (q : ℝ)) t (allPlusBridge n) (allPlusBridge n) /
        spinBridgeWeight (1 / (q : ℝ)) (allPlusBridge n) := by
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hd : 0 < siteDimension q (allPlus n) := siteDimension_pos hq' _
  have hD : 0 < swapDimension ((q : ℝ) ^ n) true :=
    swapDimension_pos (one_lt_pow₀ hq' (Nat.ne_of_gt hn)) _
  have hP : parityDimension q (allPlus n) = swapDimension ((q : ℝ) ^ n) true := by
    simp [parityDimension, swapDimension, chainSpin, allPlus, spin]
  rw [haarCollision_eq_parityDimension, hP, registered_collision_signReturn hq he ht,
    spinBridgeWeight_eq_dimension hq₀, pathLinks_allPlusBridge]
  have hK := circuitSignTransition_eq_spinBridgeCircuit (n := n) (q := q) (t := t)
    (by omega) (allPlusBridge n) (allPlusBridge n)
  simp only [pathLinks_allPlusBridge] at hK
  rw [hK, ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp [hd.ne', hD.ne']

end

end PC003844

#print axioms PC003844.circuitSignTransition_eq_spinBridgeCircuit
#print axioms PC003844.circuitSignTransition_zero_cross_sector
#print axioms PC003844.registered_collision_ratio_eq_bridge

/- The scalar log-response estimates apply to each Ising neighbor flip. -/
namespace PC003844

noncomputable section

open scoped BigOperators

def heatBathAverage (r : ℝ) (a b : Bool) (f : Bool → ℝ) : ℝ :=
  ∑ c : Bool, heatBath r a b c * f c

theorem abs_coupling_lt_one {s : ℝ} (hs : 1 < s) : |coupling s| < 1 := by
  have hd : 0 < s + 1 := by linarith
  have hn : 0 ≤ coupling s := div_nonneg (by linarith) hd.le
  rw [abs_of_nonneg hn]
  exact (div_lt_iff₀ hd).mpr (by linarith)

private theorem heatBathAverage_coupling {s : ℝ} (hs : 1 < s) (f : Bool → ℝ) :
    heatBathAverage (coupling s) true true f = (f false + s ^ 2 * f true) / (1 + s ^ 2) ∧
    heatBathAverage (coupling s) true false f = (f false + f true) / 2 ∧
    heatBathAverage (coupling s) false true f = (f false + f true) / 2 ∧
    heatBathAverage (coupling s) false false f = (f true + s ^ 2 * f false) / (1 + s ^ 2) := by
  have hr := abs_coupling_lt_one hs
  have hd : 0 < s + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [heatBathAverage, Fintype.sum_bool, heatBath_eq hr, spin, Bool.false_eq_true,
      ite_true, ite_false]
    unfold coupling
    field_simp [hd.ne']
  all_goals ring

private theorem log_normalized_twoPoint {s u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log ((u + s ^ 2 * v) / (1 + s ^ 2)) - Real.log ((u + v) / 2) =
      logResponse s (Real.log v - Real.log u) := by
  have h₁ : 0 < u + s ^ 2 * v := by positivity
  have h₂ : 0 < 1 + s ^ 2 := by positivity
  have h₃ : 0 < u + v := by positivity
  have hnorm₁ : 1 + s ^ 2 * (v / u) = (u + s ^ 2 * v) / u := by
    field_simp [hu.ne']
  have hnorm₂ : 1 + v / u = (u + v) / u := by
    field_simp [hu.ne']
  rw [logResponse, Real.exp_sub, Real.exp_log hu, Real.exp_log hv, hnorm₁, hnorm₂,
    Real.log_div h₁.ne' h₂.ne', Real.log_div h₃.ne' two_ne_zero,
    Real.log_div h₁.ne' hu.ne', Real.log_div h₃.ne' hu.ne']
  ring

theorem abs_logHeatBathAverage_eq_logResponse {s : ℝ} (hs : 1 < s) (b : Bool)
    (f : Bool → ℝ) (hf : ∀ c, 0 < f c) :
    ∃ z : ℝ, |z| = |Real.log (f true) - Real.log (f false)| ∧
      |Real.log (heatBathAverage (coupling s) true b f) -
        Real.log (heatBathAverage (coupling s) false b f)| = |logResponse s z| := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := heatBathAverage_coupling hs f
  cases b
  · refine ⟨Real.log (f false) - Real.log (f true), abs_sub_comm _ _, ?_⟩
    rw [hpm, hmm, abs_sub_comm, add_comm (f false) (f true), log_normalized_twoPoint (hf true) (hf false)]
  · refine ⟨Real.log (f true) - Real.log (f false), rfl, ?_⟩
    rw [hpp, hmp, log_normalized_twoPoint (hf false) (hf true)]

theorem exists_heatBathAverage_log_contraction {s : ℝ} (hs : 1 < s) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < coupling s ∧ ∀ (b : Bool) (f : Bool → ℝ), (∀ c, 0 < f c) →
      |Real.log (heatBathAverage (coupling s) true b f) -
        Real.log (heatBathAverage (coupling s) false b f)| ≤
        κ * |Real.log (f true) - Real.log (f false)| := by
  obtain ⟨κ, hκ, hstrict, hbound⟩ := exists_logResponse_contraction hs
  refine ⟨κ, hκ, hstrict, fun b f hf => ?_⟩
  obtain ⟨z, hz, he⟩ := abs_logHeatBathAverage_eq_logResponse hs b f hf
  rw [he, ← hz]
  exact hbound z

theorem abs_logHeatBathAverage_le {s : ℝ} (hs : 1 < s) (b : Bool)
    (f : Bool → ℝ) (hf : ∀ c, 0 < f c) :
    |Real.log (heatBathAverage (coupling s) true b f) -
      Real.log (heatBathAverage (coupling s) false b f)| ≤
      responseSlope s 1 * Real.exp |Real.log (f true) - Real.log (f false)| *
        |Real.log (f true) - Real.log (f false)| := by
  obtain ⟨z, hz, he⟩ := abs_logHeatBathAverage_eq_logResponse hs b f hf
  rw [he, ← hz]
  exact abs_logResponse_le hs z

def heatBathOdds (r : ℝ) : ℝ := (1 + r) / (1 - r)

theorem one_lt_heatBathOdds {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) : 1 < heatBathOdds r := by
  exact (lt_div_iff₀ (sub_pos.mpr hr₁)).mpr (by linarith)

theorem coupling_heatBathOdds {r : ℝ} (hr₁ : r < 1) : coupling (heatBathOdds r) = r := by
  unfold heatBathOdds coupling
  have h : 1 - r ≠ 0 := (sub_pos.mpr hr₁).ne'
  field_simp [h]
  ring

theorem responseSlope_one_eq_mean_coefficient {s : ℝ} (hs : 1 < s) :
    responseSlope s 1 = coupling s / (1 + coupling s ^ 2) := by
  unfold responseSlope coupling
  have h : s + 1 ≠ 0 := by linarith
  field_simp [h]
  ring

end

end PC003844

#print axioms PC003844.abs_logHeatBathAverage_eq_logResponse
#print axioms PC003844.exists_heatBathAverage_log_contraction
#print axioms PC003844.abs_logHeatBathAverage_le
#print axioms PC003844.coupling_heatBathOdds
#print axioms PC003844.responseSlope_one_eq_mean_coefficient

/- Probability normalization and reversibility on a fixed-endpoint Ising bridge. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

theorem abs_inverse_lt_one_of_one_lt {q : ℝ} (hq : 1 < q) : |1 / q| < 1 := by
  have hq₀ : 0 < q := by linarith
  rw [abs_of_nonneg (div_nonneg zero_le_one hq₀.le)]
  exact (div_lt_one hq₀).mpr hq

theorem spinBridgeWeight_sum {n q : ℕ} {η : Bool} (hn : 0 < n) (hq : 2 ≤ q) :
    ∑ x : SpinBridge n η, spinBridgeWeight (1 / (q : ℝ)) x = 1 := by
  let p (σ : SignConfig n) := chainSpin σ = spin η
  let f (σ : SignConfig n) := if p σ then siteDimension q σ else 0
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq₀ : (q : ℝ) ≠ 0 := by linarith
  have hd : 0 < swapDimension ((q : ℝ) ^ n) η := swapDimension_pos (one_lt_pow₀ hq' (Nat.ne_of_gt hn)) η
  have hf₁ : (∑ z : {σ : SignConfig n // p σ}, f z.val) =
      ∑ z : {σ : SignConfig n // p σ}, siteDimension q z.val := by
    exact Finset.sum_congr rfl fun z _ => ite_eq_left z.property
  have hf₂ : (∑ z : {σ : SignConfig n // ¬p σ}, f z.val) = 0 := by
    exact Finset.sum_eq_zero fun z _ => ite_eq_right z.property
  have hsum : (∑ z : {σ : SignConfig n // p σ}, siteDimension q z.val) = ∑ z, f z := by
    have hz := Fintype.sum_subtype_add_sum_subtype p f
    rwa [hf₁, hf₂, add_zero] at hz
  have hnrm : (∑ z : {σ : SignConfig n // p σ}, siteDimension q z.val) =
      swapDimension ((q : ℝ) ^ n) η := by
    rw [hsum]
    exact chainSectorDimension η
  calc
    _ = ∑ z : {σ : SignConfig n // p σ}, siteDimension q z.val / swapDimension ((q : ℝ) ^ n) η := by
      apply Fintype.sum_equiv (parityBridgeEquiv n η).symm
      intro x
      exact spinBridgeWeight_eq_dimension hq₀ x
    _ = _ := by rw [← Finset.sum_div, hnrm, div_self hd.ne']

theorem spinLayerKernel_stationary {n : ℕ} {η : Bool} {q : ℝ} (hq : 1 < q)
    (s : ℕ) (y : SpinBridge n η) :
    ∑ x : SpinBridge n η, spinBridgeWeight (1 / q) x * spinLayerKernel (1 / q) s x.val y.val =
      spinBridgeWeight (1 / q) y := by
  have hq₀ : q ≠ 0 := by linarith
  simp_rw [spinBridgeKernel_balance (s := s) hq₀ _ y]
  rw [← Finset.mul_sum, spinLayerKernel_sum (abs_inverse_lt_one_of_one_lt hq), mul_one]

theorem spinLayerApply_weighted_symm {n : ℕ} {η : Bool} {q : ℝ} (hq : q ≠ 0)
    (s : ℕ) (f g : SpinBridge n η → ℝ) :
    (∑ x, spinBridgeWeight (1 / q) x * f x * spinLayerApply (1 / q) s g x) =
      ∑ y, spinBridgeWeight (1 / q) y * spinLayerApply (1 / q) s f y * g y := by
  calc
    _ = ∑ x : SpinBridge n η, ∑ y : SpinBridge n η,
          (spinBridgeWeight (1 / q) x * spinLayerKernel (1 / q) s x.val y.val) *
            (f x * g y) := by
      simp only [spinLayerApply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y : SpinBridge n η, ∑ x : SpinBridge n η,
          (spinBridgeWeight (1 / q) y * spinLayerKernel (1 / q) s y.val x.val) *
            (f x * g y) := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [spinBridgeKernel_balance (s := s) hq x y]
    _ = _ := by
      simp only [spinLayerApply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem spinLayerApply_preserves_average {n : ℕ} {η : Bool} {q : ℝ} (hq : 1 < q)
    (s : ℕ) (f : SpinBridge n η → ℝ) :
    (∑ x, spinBridgeWeight (1 / q) x * spinLayerApply (1 / q) s f x) =
      ∑ x, spinBridgeWeight (1 / q) x * f x := by
  calc
    _ = ∑ x : SpinBridge n η, ∑ y : SpinBridge n η,
          (spinBridgeWeight (1 / q) x * spinLayerKernel (1 / q) s x.val y.val) * f y := by
      simp only [spinLayerApply, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, spinLayerKernel_stationary hq]

end

end PC003844

#print axioms PC003844.spinBridgeWeight_sum
#print axioms PC003844.spinLayerKernel_stationary
#print axioms PC003844.spinLayerApply_weighted_symm
#print axioms PC003844.spinLayerApply_preserves_average

/- Exact two-layer transition formula and positivity at every later depth. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

@[simp] theorem spinBridgeCircuit_zero (n : ℕ) (η : Bool) (r : ℝ) :
    spinBridgeCircuit n η r 0 = 1 := rfl

theorem spinBridgeCircuit_succ (n : ℕ) (η : Bool) (r : ℝ) (t : ℕ) :
    spinBridgeCircuit n η r (t + 1) = spinBridgeStep r t * spinBridgeCircuit n η r t := by
  unfold spinBridgeCircuit orderedLayerProduct
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  rfl

theorem spinLayerKernel_pos_of_sameExterior {n s : ℕ} {r : ℝ} (hr : |r| < 1)
    {x y : SpinPath n} (h : sameExterior s x y) : 0 < spinLayerKernel r s x y := by
  unfold sameExterior at h
  rw [spinLayerKernel, ite_eq_left h]
  exact Finset.prod_pos (fun _ _ => heatBath_pos hr _ _ _)

theorem spinLayerKernel_nonneg {n s : ℕ} {r : ℝ} (hr : |r| < 1) (x y : SpinPath n) :
    0 ≤ spinLayerKernel r s x y := by
  by_cases h : sameExterior s x y
  · exact (spinLayerKernel_pos_of_sameExterior hr h).le
  · exact (ite_eq_right h).ge

private theorem updated_zero_not_one {n : ℕ} {j : Fin (n + 1)} (h : updatedVertex 0 j) :
    ¬updatedVertex 1 j := by
  rw [updatedVertex_iff] at h ⊢
  omega

private theorem endpoints_of_neither_update {n : ℕ} {j : Fin (n + 1)}
    (h₀ : ¬updatedVertex 0 j) (h₁ : ¬updatedVertex 1 j) : j = 0 ∨ j = Fin.last n := by
  rw [updatedVertex_iff] at h₀ h₁
  have hj := j.isLt
  have h : j.val = 0 ∨ j.val = n := by omega
  exact h.imp Fin.ext Fin.ext

def twoLayerIntermediate {n : ℕ} {η : Bool} (x y : SpinBridge n η) : SpinBridge n η :=
  fillBridgeMidpoints 0 x (fun b => y.val b.val.succ)

theorem twoLayerIntermediate_iff {n : ℕ} {η : Bool} (x y z : SpinBridge n η) :
    (sameExterior 0 x.val z.val ∧ sameExterior 1 z.val y.val) ↔ z = twoLayerIntermediate x y := by
  constructor
  · rintro ⟨h₀, h₁⟩
    apply Subtype.ext
    funext j
    change z.val j = fillMidpoints 0 x.val (fun b => y.val b.val.succ) j
    by_cases hj : updatedVertex 0 j
    · obtain ⟨b, rfl⟩ := hj
      rw [fillMidpoints_bond]
      exact h₁ _ (updated_zero_not_one ⟨b, rfl⟩)
    · rw [fillMidpoints_fixed _ _ _ hj]
      exact (h₀ j hj).symm
  · rintro rfl
    constructor
    · intro j hj
      exact (fillMidpoints_fixed x.val (fun b => y.val b.val.succ) j hj).symm
    · intro j h₁
      change fillMidpoints 0 x.val (fun b => y.val b.val.succ) j = y.val j
      by_cases h₀ : updatedVertex 0 j
      · obtain ⟨b, rfl⟩ := h₀
        exact fillMidpoints_bond _ _ _
      · rw [fillMidpoints_fixed _ _ _ h₀]
        rcases endpoints_of_neither_update h₀ h₁ with hj | hj
        · rw [hj, x.property.1, y.property.1]
        · rw [hj, x.property.2, y.property.2]

theorem spinBridgeCircuit_two {n : ℕ} {η : Bool} (r : ℝ) (x y : SpinBridge n η) :
    spinBridgeCircuit n η r 2 y x =
      spinLayerKernel r 1 (twoLayerIntermediate x y).val y.val *
        spinLayerKernel r 0 x.val (twoLayerIntermediate x y).val := by
  rw [spinBridgeCircuit_succ n η r 1, spinBridgeCircuit_succ n η r 0, spinBridgeCircuit_zero,
    mul_one, Matrix.mul_apply, Finset.sum_eq_single (twoLayerIntermediate x y)]
  · rfl
  · intro z _ hz
    by_cases h₀ : sameExterior 0 x.val z.val
    · have h₁ : ¬sameExterior 1 z.val y.val :=
        fun h => hz ((twoLayerIntermediate_iff x y z).mp ⟨h₀, h⟩)
      change spinLayerKernel r 1 z.val y.val * spinLayerKernel r 0 x.val z.val = 0
      rw [show spinLayerKernel r 1 z.val y.val = 0 from ite_eq_right h₁, zero_mul]
    · change spinLayerKernel r 1 z.val y.val * spinLayerKernel r 0 x.val z.val = 0
      rw [show spinLayerKernel r 0 x.val z.val = 0 from ite_eq_right h₀, mul_zero]
  · simp

theorem spinBridgeCircuit_nonneg {n : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1)
    (x y : SpinBridge n η) (t : ℕ) : 0 ≤ spinBridgeCircuit n η r t y x := by
  induction t generalizing y with
  | zero =>
    rw [spinBridgeCircuit_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [spinBridgeCircuit_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (spinLayerKernel_nonneg hr _ _) (ih z)

theorem spinBridgeCircuit_pos {n : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1)
    (x y : SpinBridge n η) (t : ℕ) (ht : 2 ≤ t) : 0 < spinBridgeCircuit n η r t y x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero =>
    rw [Nat.add_zero, spinBridgeCircuit_two]
    obtain ⟨h₀, h₁⟩ := (twoLayerIntermediate_iff x y (twoLayerIntermediate x y)).mpr rfl
    exact mul_pos (spinLayerKernel_pos_of_sameExterior hr h₁) (spinLayerKernel_pos_of_sameExterior hr h₀)
  | succ k ih =>
    rw [Nat.add_succ, spinBridgeCircuit_succ, Matrix.mul_apply]
    have hdiag : 0 < spinBridgeStep r (2 + k) y y :=
      spinLayerKernel_pos_of_sameExterior hr (fun _ _ => rfl)
    exact (mul_pos hdiag ih).trans_le
      (Finset.single_le_sum
        (f := fun z => spinBridgeStep r (2 + k) y z * spinBridgeCircuit n η r (2 + k) z x)
        (fun z _ => mul_nonneg (spinLayerKernel_nonneg (s := 2 + k) hr z.val y.val)
          (spinBridgeCircuit_nonneg hr x z (2 + k))) (Finset.mem_univ y))

end

end PC003844

#print axioms PC003844.spinBridgeCircuit_succ
#print axioms PC003844.twoLayerIntermediate_iff
#print axioms PC003844.spinBridgeCircuit_two
#print axioms PC003844.spinBridgeCircuit_pos

/- The likelihood ratio evolves by conditional expectation on the spin bridge. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

theorem spinBridgeCircuit_stochastic {n : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1)
    (t : ℕ) (x : SpinBridge n η) : (∑ y : SpinBridge n η, spinBridgeCircuit n η r t y x) = 1 := by
  induction t with
  | zero => simp [spinBridgeCircuit_zero, Matrix.one_apply]
  | succ t ih =>
    simp only [spinBridgeCircuit_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [spinBridgeStep, ← Finset.sum_mul, spinLayerKernel_sum hr, one_mul, ih]

def bridgeLikelihood {n : ℕ} {η : Bool} (r : ℝ) (t : ℕ) (x y : SpinBridge n η) : ℝ :=
  spinBridgeCircuit n η r t y x / spinBridgeWeight r y

theorem bridgeLikelihood_pos {n : ℕ} {η : Bool} {r : ℝ} (hn : 0 < n) (hr : |r| < 1)
    (t : ℕ) (ht : 2 ≤ t) (x y : SpinBridge n η) : 0 < bridgeLikelihood r t x y :=
  div_pos (spinBridgeCircuit_pos hr x y t ht) (spinBridgeWeight_pos hr hn y)

theorem bridgeLikelihood_normalization {n : ℕ} {η : Bool} {r : ℝ} (hn : 0 < n) (hr : |r| < 1)
    (t : ℕ) (x : SpinBridge n η) :
    ∑ y : SpinBridge n η, spinBridgeWeight r y * bridgeLikelihood r t x y = 1 := by
  calc
    _ = ∑ y : SpinBridge n η, spinBridgeCircuit n η r t y x := by
      apply Finset.sum_congr rfl
      intro y _
      have hy := (spinBridgeWeight_pos hr hn y).ne'
      unfold bridgeLikelihood
      field_simp [hy]
    _ = _ := spinBridgeCircuit_stochastic hr t x

theorem bridgeLikelihood_step {n : ℕ} {η : Bool} {q : ℝ} (hn : 0 < n) (hq : 1 < q)
    (t : ℕ) (x y : SpinBridge n η) :
    bridgeLikelihood (1 / q) (t + 1) x y =
      spinLayerApply (1 / q) t (bridgeLikelihood (1 / q) t x) y := by
  let r := 1 / q
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq
  have hq₀ : q ≠ 0 := by linarith
  have hpos (z : SpinBridge n η) : spinBridgeWeight r z ≠ 0 :=
    (spinBridgeWeight_pos hr hn z).ne'
  change bridgeLikelihood r (t + 1) x y = _
  unfold bridgeLikelihood spinLayerApply
  rw [spinBridgeCircuit_succ, Matrix.mul_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  have hb : spinLayerKernel r t z.val y.val / spinBridgeWeight r y =
      spinLayerKernel r t y.val z.val / spinBridgeWeight r z := by
    apply (div_eq_div_iff (hpos y) (hpos z)).mpr
    simpa only [mul_comm] using spinBridgeKernel_balance (s := t) hq₀ z y
  change (spinLayerKernel r t z.val y.val * spinBridgeCircuit n η r t z x) /
      spinBridgeWeight r y =
    spinLayerKernel r t y.val z.val * (spinBridgeCircuit n η r t z x / spinBridgeWeight r z)
  calc
    _ = (spinLayerKernel r t z.val y.val / spinBridgeWeight r y) *
          spinBridgeCircuit n η r t z x := by ring
    _ = (spinLayerKernel r t y.val z.val / spinBridgeWeight r z) *
          spinBridgeCircuit n η r t z x := by rw [hb]
    _ = _ := by ring

theorem bridgeLikelihood_fixed {n : ℕ} {η : Bool} {q : ℝ} (hn : 0 < n) (hq : 1 < q)
    (t : ℕ) (x y z : SpinBridge n η) (h : sameExterior t y.val z.val) :
    bridgeLikelihood (1 / q) (t + 1) x y = bridgeLikelihood (1 / q) (t + 1) x z := by
  rw [bridgeLikelihood_step hn hq t x y, bridgeLikelihood_step hn hq t x z]
  exact spinLayerApply_fixed _ h

end

end PC003844

#print axioms PC003844.spinBridgeCircuit_stochastic
#print axioms PC003844.bridgeLikelihood_normalization
#print axioms PC003844.bridgeLikelihood_step
#print axioms PC003844.bridgeLikelihood_fixed

/- Separate one coordinate of a product expectation and compare its two conditional values. -/
namespace PC003844

noncomputable section

open scoped BigOperators

def agreeOff {I : Type} (i : I) (x y : I → Bool) : Prop :=
  ∀ j, j ≠ i → x j = y j

def logCoordinateBound {I : Type} (F : (I → Bool) → ℝ) (i : I) (L : ℝ) : Prop :=
  ∀ x y, agreeOff i x y → |Real.log (F x) - Real.log (F y)| ≤ L

def productExpectation {I : Type} [Fintype I] [DecidableEq I]
    (p : I → Bool → ℝ) (F : (I → Bool) → ℝ) : ℝ :=
  ∑ v : I → Bool, (∏ i, p i (v i)) * F v

private def insertCoordinate {I : Type} [DecidableEq I] (i : I) (c : Bool)
    (w : {j : I // j ≠ i} → Bool) : I → Bool :=
  fun j => if hj : j = i then c else w ⟨j, hj⟩

private theorem insertCoordinate_at {I : Type} [DecidableEq I] (i : I) (c : Bool)
    (w : {j : I // j ≠ i} → Bool) : insertCoordinate i c w i = c := by
  simp [insertCoordinate]

private theorem insertCoordinate_away {I : Type} [DecidableEq I]
    (i : I) (c : Bool) (w : {j : I // j ≠ i} → Bool) (j : I) (hj : j ≠ i) :
    insertCoordinate i c w j = w ⟨j, hj⟩ := by
  simp [insertCoordinate, hj]

private def coordinateEquiv {I : Type} [DecidableEq I] (i : I) :
    (I → Bool) ≃ Bool × ({j : I // j ≠ i} → Bool) where
  toFun v := (v i, fun j => v j.val)
  invFun u := insertCoordinate i u.1 u.2
  left_inv v := by
    funext j
    by_cases hj : j = i
    · subst j
      exact insertCoordinate_at _ _ _
    · exact insertCoordinate_away _ _ _ _ hj
  right_inv u := by
    exact Prod.ext (insertCoordinate_at _ _ _) (funext fun j =>
      insertCoordinate_away _ _ _ _ j.property)

def coordinateConditionalSum {I : Type} [Fintype I] [DecidableEq I]
    (p : I → Bool → ℝ) (F : (I → Bool) → ℝ) (i : I) (c : Bool) : ℝ :=
  ∑ v : {j : I // j ≠ i} → Bool, (∏ j : {j : I // j ≠ i}, p j.val (v j)) *
    F (insertCoordinate i c v)

theorem productExpectation_update {I : Type} [Fintype I] [DecidableEq I]
    (p : I → Bool → ℝ) (F : (I → Bool) → ℝ) (i : I) (q : Bool → ℝ) :
    productExpectation (Function.update p i q) F =
      ∑ c : Bool, q c * coordinateConditionalSum p F i c := by
  unfold productExpectation
  calc
    _ = ∑ v : Bool × ({j : I // j ≠ i} → Bool),
          (q v.1 * ∏ j : {j : I // j ≠ i}, p j.val (v.2 j)) *
            F (insertCoordinate i v.1 v.2) := by
      apply Fintype.sum_equiv (coordinateEquiv i)
      intro v
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
      have hv : insertCoordinate i ((coordinateEquiv i) v).1 ((coordinateEquiv i) v).2 = v :=
        (coordinateEquiv i).symm_apply_apply v
      rw [hv, Function.update_self]
      have hu (j : {j : I // j ≠ i}) : Function.update p i q j.val = p j.val :=
        Function.update_of_ne j.property _ _
      simp only [hu]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro c _
      simp only [coordinateConditionalSum, Finset.mul_sum, mul_assoc]

theorem productExpectation_pos {I : Type} [Fintype I] [DecidableEq I]
    {p : I → Bool → ℝ} {F : (I → Bool) → ℝ}
    (hp : ∀ i c, 0 < p i c) (hF : ∀ v, 0 < F v) : 0 < productExpectation p F := by
  exact Finset.sum_pos (fun v _ => mul_pos (Finset.prod_pos fun i _ => hp i (v i)) (hF v))
    ⟨fun _ => false, Finset.mem_univ _⟩

theorem coordinateConditionalSum_pos {I : Type} [Fintype I] [DecidableEq I]
    {p : I → Bool → ℝ} {F : (I → Bool) → ℝ}
    (hp : ∀ i c, 0 < p i c) (hF : ∀ v, 0 < F v) (i : I) (c : Bool) :
    0 < coordinateConditionalSum p F i c := by
  exact Finset.sum_pos
    (fun v _ => mul_pos (Finset.prod_pos (fun j _ => hp j.val (v j))) (hF _))
    ⟨fun _ => false, Finset.mem_univ _⟩

/-- Logarithmic oscillation is equivalent to two multiplicative comparisons. -/
theorem abs_log_sub_le_iff {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ L ↔
      a ≤ Real.exp L * b ∧ b ≤ Real.exp L * a := by
  have h₁ : a ≤ Real.exp L * b ↔ Real.log a ≤ L + Real.log b := by
    rw [← Real.log_le_log_iff ha (mul_pos (Real.exp_pos L) hb),
      Real.log_mul (Real.exp_pos L).ne' hb.ne', Real.log_exp]
  have h₂ : b ≤ Real.exp L * a ↔ Real.log b ≤ L + Real.log a := by
    rw [← Real.log_le_log_iff hb (mul_pos (Real.exp_pos L) ha),
      Real.log_mul (Real.exp_pos L).ne' ha.ne', Real.log_exp]
  rw [h₁, h₂, abs_le]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, by linarith⟩

theorem log_coordinateConditionalSum_bound {I : Type} [Fintype I] [DecidableEq I]
    {p : I → Bool → ℝ} {F : (I → Bool) → ℝ} (hp : ∀ j c, 0 < p j c)
    (hF : ∀ v, 0 < F v) {i : I} {L : ℝ} (hL : logCoordinateBound F i L)
    (a b : Bool) :
    |Real.log (coordinateConditionalSum p F i a) -
      Real.log (coordinateConditionalSum p F i b)| ≤ L := by
  apply (abs_log_sub_le_iff (coordinateConditionalSum_pos hp hF i a)
    (coordinateConditionalSum_pos hp hF i b)).mpr
  have hcompare (c d : Bool) (v : {j : I // j ≠ i} → Bool) :
      F (insertCoordinate i c v) ≤ Real.exp L * F (insertCoordinate i d v) := by
    have he : agreeOff i (insertCoordinate i c v) (insertCoordinate i d v) := fun j hj =>
      (insertCoordinate_away i c v j hj).trans (insertCoordinate_away i d v j hj).symm
    exact ((abs_log_sub_le_iff (hF _) (hF _)).mp (hL _ _ he)).1
  have hsum (c d : Bool) :
      coordinateConditionalSum p F i c ≤ Real.exp L * coordinateConditionalSum p F i d := by
    simp only [coordinateConditionalSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    calc
      _ ≤ (∏ j : {j : I // j ≠ i}, p j.val (v j)) *
            (Real.exp L * F (insertCoordinate i d v)) :=
        mul_le_mul_of_nonneg_left (hcompare c d v) (Finset.prod_nonneg (fun j _ => (hp _ _).le))
      _ = _ := by ring
  exact ⟨hsum a b, hsum b a⟩

end

end PC003844

#print axioms PC003844.productExpectation_update
#print axioms PC003844.log_coordinateConditionalSum_bound

/- Replace the changed factors of a product expectation one at a time. -/
namespace PC003844

noncomputable section

open scoped BigOperators

theorem logProductExpectation_single_update {I : Type} [Fintype I] [DecidableEq I]
    {p : I → Bool → ℝ} {F : (I → Bool) → ℝ} (hp : ∀ i c, 0 < p i c)
    (hF : ∀ v, 0 < F v) {i : I} {L D : ℝ} (hL : logCoordinateBound F i L)
    (a b : Bool → ℝ)
    (hpair : ∀ g : Bool → ℝ, (∀ c, 0 < g c) →
      |Real.log (g true) - Real.log (g false)| ≤ L →
      |Real.log (∑ c, a c * g c) - Real.log (∑ c, b c * g c)| ≤ D) :
    |Real.log (productExpectation (Function.update p i a) F) -
      Real.log (productExpectation (Function.update p i b) F)| ≤ D := by
  simp only [productExpectation_update]
  exact hpair _ (coordinateConditionalSum_pos hp hF i)
    (log_coordinateConditionalSum_bound hp hF hL true false)

private def mixedWeights {I : Type} [DecidableEq I] (A : Finset I)
    (p q : I → Bool → ℝ) (i : I) : Bool → ℝ :=
  if i ∈ A then p i else q i

private theorem mixedWeights_insert {I : Type} [DecidableEq I] (A : Finset I)
    (p q : I → Bool → ℝ) (i : I) :
    mixedWeights (insert i A) p q = Function.update (mixedWeights A p q) i (p i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mixedWeights]
  · simp [mixedWeights, h]

private theorem mixedWeights_update_outside {I : Type} [DecidableEq I] {A : Finset I}
    (p q : I → Bool → ℝ) {i : I} (hi : i ∉ A) :
    Function.update (mixedWeights A p q) i (q i) = mixedWeights A p q := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mixedWeights, hi]
  · simp [Function.update_of_ne h]

theorem logProductExpectation_compare {I : Type} [Fintype I] [DecidableEq I]
    (A : Finset I) (p q : I → Bool → ℝ) (F : (I → Bool) → ℝ) (D : ℝ)
    (hp : ∀ i c, 0 < p i c) (hq : ∀ i c, 0 < q i c)
    (houtside : ∀ i, i ∉ A → p i = q i)
    (hchange : ∀ i ∈ A, ∀ w : I → Bool → ℝ, (∀ j c, 0 < w j c) →
      |Real.log (productExpectation (Function.update w i (p i)) F) -
        Real.log (productExpectation (Function.update w i (q i)) F)| ≤ D) :
    |Real.log (productExpectation p F) - Real.log (productExpectation q F)| ≤ (A.card : ℝ) * D := by
  let E (S : Finset I) := Real.log (productExpectation (mixedWeights S p q) F)
  have hs (S : Finset I) (hS : S ⊆ A) :
      |E S - Real.log (productExpectation q F)| ≤ (S.card : ℝ) * D := by
    induction S using Finset.induction_on with
    | empty =>
      have he : mixedWeights (∅ : Finset I) p q = q := by
        funext j
        simp [mixedWeights]
      simp [E, he]
    | insert i S hi ih =>
      have hiA : i ∈ A := hS (Finset.mem_insert_self _ _)
      have hSA : S ⊆ A := fun _ hj => hS (Finset.mem_insert_of_mem hj)
      have hpos (j : I) (c : Bool) : 0 < mixedWeights S p q j c := by
        unfold mixedWeights
        split_ifs
        · exact hp j c
        · exact hq j c
      have hstep : |E (insert i S) - E S| ≤ D := by
        simpa only [E, mixedWeights_insert, mixedWeights_update_outside p q hi] using
          hchange i hiA (mixedWeights S p q) hpos
      calc
        _ ≤ |E (insert i S) - E S| + |E S - Real.log (productExpectation q F)| :=
          abs_sub_le _ _ _
        _ ≤ D + (S.card : ℝ) * D := add_le_add hstep (ih hSA)
        _ = _ := by rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]; ring
  have hA : mixedWeights A p q = p := by
    funext j
    by_cases hj : j ∈ A
    · simp [mixedWeights, hj]
    · simp [mixedWeights, hj, houtside j hj]
  simpa only [E, hA] using hs A (Finset.Subset.refl A)

end

end PC003844

#print axioms PC003844.logProductExpectation_single_update
#print axioms PC003844.logProductExpectation_compare

/- A bound for changing either of the two neighbors of one resampled spin. -/
namespace PC003844

noncomputable section

open scoped BigOperators

def heatBathNeighborLogBound (r L D : ℝ) : Prop :=
  ∀ a b a' b' : Bool, (a = a' ∨ b = b') → ∀ f : Bool → ℝ, (∀ c, 0 < f c) →
    |Real.log (f true) - Real.log (f false)| ≤ L →
    |Real.log (heatBathAverage r a b f) - Real.log (heatBathAverage r a' b' f)| ≤ D

private theorem heatBathAverage_symm {r : ℝ} (hr : |r| < 1) (a b : Bool) (f : Bool → ℝ) :
    heatBathAverage r a b f = heatBathAverage r b a f := by
  apply Finset.sum_congr rfl
  intro c _
  rw [heatBath_eq hr a b c, heatBath_eq hr b a c, add_comm (spin a) (spin b)]

private theorem heatBathNeighborLogBound_of_first {r L D : ℝ} (hr : |r| < 1) (hD : 0 ≤ D)
    (h : ∀ b : Bool, ∀ f : Bool → ℝ, (∀ c, 0 < f c) →
      |Real.log (f true) - Real.log (f false)| ≤ L →
      |Real.log (heatBathAverage r true b f) - Real.log (heatBathAverage r false b f)| ≤ D) :
    heatBathNeighborLogBound r L D := by
  have hfirst (a a' b : Bool) (f : Bool → ℝ) (hf : ∀ c, 0 < f c)
      (hL : |Real.log (f true) - Real.log (f false)| ≤ L) :
      |Real.log (heatBathAverage r a b f) - Real.log (heatBathAverage r a' b f)| ≤ D := by
    cases a <;> cases a'
    · simpa only [sub_self, abs_zero] using hD
    · rw [abs_sub_comm]
      exact h b f hf hL
    · exact h b f hf hL
    · simpa only [sub_self, abs_zero] using hD
  intro a b a' b' hab f hf hL
  rcases hab with hA | hB
  · subst a'
    rw [heatBathAverage_symm hr a b f, heatBathAverage_symm hr a b' f]
    exact hfirst b b' a f hf hL
  · subst b'
    exact hfirst a a' b f hf hL

theorem exists_heatBathNeighbor_contraction {s : ℝ} (hs : 1 < s) :
    ∃ k : ℝ, 0 ≤ k ∧ k < coupling s ∧
      ∀ L : ℝ, 0 ≤ L → heatBathNeighborLogBound (coupling s) L (k * L) := by
  obtain ⟨k, hk, hstrict, h⟩ := exists_heatBathAverage_log_contraction hs
  refine ⟨k, hk, hstrict, fun L hL => ?_⟩
  apply heatBathNeighborLogBound_of_first (abs_coupling_lt_one hs) (mul_nonneg hk hL)
  intro b f hf hLf
  exact (h b f hf).trans (mul_le_mul_of_nonneg_left hLf hk)

theorem heatBathNeighbor_sharp_bound {s : ℝ} (hs : 1 < s) (L : ℝ) (hL : 0 ≤ L) :
    heatBathNeighborLogBound (coupling s) L (responseSlope s 1 * Real.exp L * L) := by
  have hb : 0 ≤ responseSlope s 1 := responseSlope_nonneg hs one_pos
  have he : 0 ≤ responseSlope s 1 * Real.exp L := mul_nonneg hb (Real.exp_pos L).le
  apply heatBathNeighborLogBound_of_first (abs_coupling_lt_one hs) (mul_nonneg he hL)
  intro b f hf hLf
  have h := abs_logHeatBathAverage_le hs b f hf
  refine h.trans (mul_le_mul ?_ hLf (abs_nonneg _) he)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hLf) hb

end

end PC003844

#print axioms PC003844.exists_heatBathNeighbor_contraction
#print axioms PC003844.heatBathNeighbor_sharp_bound

/- At most two resampling weights change when one fixed spin is flipped. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

def bridgeLogBound {n : ℕ} {η : Bool} (f : SpinBridge n η → ℝ) (L : ℝ) : Prop :=
  ∀ j : Fin (n + 1), ∀ x y : SpinBridge n η, agreeOff j x.val y.val →
    |Real.log (f x) - Real.log (f y)| ≤ L

private theorem fillBridgeMidpoints_agreeOff_bond {n s : ℕ} {η : Bool}
    (x : SpinBridge n η) (b : Bond n s) (v w : Bond n s → Bool) (h : agreeOff b v w) :
    agreeOff b.val.succ (fillBridgeMidpoints s x v).val (fillBridgeMidpoints s x w).val := by
  intro j hj
  change fillMidpoints s x.val v j = fillMidpoints s x.val w j
  by_cases he : updatedVertex s j
  · obtain ⟨a, rfl⟩ := he
    rw [fillMidpoints_bond, fillMidpoints_bond]
    exact h a (fun ha => hj (congrArg (fun k : Bond n s => k.val.succ) ha))
  · rw [fillMidpoints_fixed _ _ _ he, fillMidpoints_fixed _ _ _ he]

private theorem fillBridgeMidpoints_agreeOff_base {n s : ℕ} {η : Bool}
    (j : Fin (n + 1)) (x y : SpinBridge n η) (v : Bond n s → Bool)
    (h : agreeOff j x.val y.val) :
    agreeOff j (fillBridgeMidpoints s x v).val (fillBridgeMidpoints s y v).val := by
  intro i hi
  change fillMidpoints s x.val v i = fillMidpoints s y.val v i
  by_cases he : updatedVertex s i
  · obtain ⟨b, rfl⟩ := he
    rw [fillMidpoints_bond, fillMidpoints_bond]
  · rw [fillMidpoints_fixed _ _ _ he, fillMidpoints_fixed _ _ _ he]
    exact h i hi

private def touchingBonds {n : ℕ} (s : ℕ) (j : Fin (n + 1)) : Finset (Bond n s) :=
  Finset.univ.filter fun b => b.val.castSucc = j ∨ (rightSite b).succ = j

private theorem card_touchingBonds_le_two {n s : ℕ} (j : Fin (n + 1)) :
    (touchingBonds s j).card ≤ 2 := by
  let A := (Finset.univ : Finset (Bond n s)).filter fun b => b.val.castSucc = j
  let B := (Finset.univ : Finset (Bond n s)).filter fun b => (rightSite b).succ = j
  have he : touchingBonds s j = A ∪ B := by
    ext b
    simp [touchingBonds, A, B]
  have hA : A.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    have ha' : a.val.castSucc = j := (Finset.mem_filter.mp ha).2
    have hb' : b.val.castSucc = j := (Finset.mem_filter.mp hb).2
    have h := congrArg (fun z : Fin (n + 1) => z.val) (ha'.trans hb'.symm)
    exact Subtype.ext (Fin.ext h)
  have hB : B.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    have ha' : (rightSite a).succ = j := (Finset.mem_filter.mp ha).2
    have hb' : (rightSite b).succ = j := (Finset.mem_filter.mp hb).2
    have h := congrArg (fun z : Fin (n + 1) => z.val) (ha'.trans hb'.symm)
    apply Subtype.ext
    apply Fin.ext
    change a.val.val + 1 + 1 = b.val.val + 1 + 1 at h
    omega
  rw [he]
  exact (Finset.card_union_le A B).trans (by omega)

private theorem spinLayerApply_log_compare {n s : ℕ} {η : Bool} {r L D : ℝ}
    (hr : |r| < 1) (hD : 0 ≤ D) (hNbr : heatBathNeighborLogBound r L D)
    (f : SpinBridge n η → ℝ) (hF : ∀ x, 0 < f x) (hL : bridgeLogBound f L)
    (j : Fin (n + 1)) (x y : SpinBridge n η) (hxy : agreeOff j x.val y.val)
    (hfibre : ∀ w : Bond n s → Bool, f (fillBridgeMidpoints s x w) = f (fillBridgeMidpoints s y w)) :
    |Real.log (spinLayerApply r s f x) - Real.log (spinLayerApply r s f y)| ≤ 2 * D := by
  let A := touchingBonds s j
  let p (b : Bond n s) (c : Bool) := heatBath r (x.val b.val.castSucc) (x.val (rightSite b).succ) c
  let q (b : Bond n s) (c : Bool) := heatBath r (y.val b.val.castSucc) (y.val (rightSite b).succ) c
  let F (w : Bond n s → Bool) := f (fillBridgeMidpoints s x w)
  have hlocal (b : Bond n s) : logCoordinateBound F b L :=
    fun v w he => hL b.val.succ _ _ (fillBridgeMidpoints_agreeOff_bond x b v w he)
  have hout (b : Bond n s) (hb : b ∉ A) : p b = q b := by
    have hn : ¬(b.val.castSucc = j ∨ (rightSite b).succ = j) := by
      simpa [A, touchingBonds] using hb
    funext c
    change heatBath r (x.val b.val.castSucc) (x.val (rightSite b).succ) c =
      heatBath r (y.val b.val.castSucc) (y.val (rightSite b).succ) c
    rw [hxy _ (fun h => hn (Or.inl h)), hxy _ (fun h => hn (Or.inr h))]
  have hchange (b : Bond n s) (_ : b ∈ A) (w : Bond n s → Bool → ℝ)
      (hw : ∀ a c, 0 < w a c) :
      |Real.log (productExpectation (Function.update w b (p b)) F) -
        Real.log (productExpectation (Function.update w b (q b)) F)| ≤ D := by
    apply logProductExpectation_single_update hw (fun v => hF _) (hlocal b)
    intro g hg hLg
    have hn : x.val b.val.castSucc = y.val b.val.castSucc ∨
        x.val (rightSite b).succ = y.val (rightSite b).succ := by
      by_cases he : b.val.castSucc = j
      · right
        apply hxy
        intro h
        have h' := congrArg (fun z : Fin (n + 1) => z.val) (he.trans h.symm)
        change b.val.val = b.val.val + 1 + 1 at h'
        omega
      · exact Or.inl (hxy _ he)
    exact hNbr _ _ _ _ hn g hg hLg
  calc
    _ = |Real.log (productExpectation p F) - Real.log (productExpectation q F)| := by
      simp only [spinLayerApply_product, productExpectation, p, q, F, hfibre]
    _ ≤ (A.card : ℝ) * D :=
      logProductExpectation_compare A p q F D (fun b c => heatBath_pos hr _ _ c)
        (fun b c => heatBath_pos hr _ _ c) hout hchange
    _ ≤ 2 * D := mul_le_mul_of_nonneg_right (by exact_mod_cast card_touchingBonds_le_two j) hD

theorem bridgeLogBound_update {n s : ℕ} {η : Bool} {r L D : ℝ} (hr : |r| < 1)
    (hD : 0 ≤ D) (hNbr : heatBathNeighborLogBound r L D) (f : SpinBridge n η → ℝ)
    (hF : ∀ x, 0 < f x) (hL : bridgeLogBound f L)
    (hprev : ∀ x y : SpinBridge n η, sameExterior s x.val y.val → f x = f y) :
    bridgeLogBound (spinLayerApply r (s + 1) f) (2 * D) := by
  intro j x y hxy
  have hzero : 0 ≤ 2 * D := by positivity
  by_cases hj : updatedVertex (s + 1) j
  · have he : sameExterior (s + 1) x.val y.val :=
      fun i hi => hxy i (fun h => hi (h.symm ▸ hj))
    simpa only [spinLayerApply_fixed f he, sub_self, abs_zero] using hzero
  · by_cases h₀ : j = 0
    · have he : x = y := by
        apply Subtype.ext
        funext i
        by_cases hi : i = j
        · rw [hi, h₀, x.property.1, y.property.1]
        · exact hxy i hi
      simpa only [he, sub_self, abs_zero] using hzero
    by_cases hn : j = Fin.last n
    · have he : x = y := by
        apply Subtype.ext
        funext i
        by_cases hi : i = j
        · rw [hi, hn, x.property.2, y.property.2]
        · exact hxy i hi
      simpa only [he, sub_self, abs_zero] using hzero
    have hi : updatedVertex s j := by
      rw [updatedVertex_iff] at hj ⊢
      have h₀' : j.val ≠ 0 := fun h => h₀ (Fin.ext h)
      have hn' : j.val ≠ n := fun h => hn (Fin.ext h)
      have hh := j.isLt
      omega
    apply spinLayerApply_log_compare hr hD hNbr f hF hL j x y hxy
    intro v
    apply hprev
    intro k hk
    exact fillBridgeMidpoints_agreeOff_base j x y v hxy k (fun h => hk (h.symm ▸ hi))

end

end PC003844

#print axioms PC003844.bridgeLogBound_update

/- Exponential decay of the bridge log oscillation from the two-layer initial bound. -/
namespace PC003844

noncomputable section

def heatBathRate (r : ℝ) : ℝ := 2 * r / (1 + r ^ 2)

theorem heatBathRate_pos {r : ℝ} (hr : 0 < r) : 0 < heatBathRate r :=
  div_pos (mul_pos two_pos hr) (by positivity)

theorem heatBathRate_lt_one {r : ℝ} (hr : r < 1) : heatBathRate r < 1 := by
  apply (div_lt_one (by positivity : 0 < (1 : ℝ) + r ^ 2)).mpr
  have h := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hr) : r - 1 ≠ 0)
  nlinarith

theorem bridgeLogBound_mono {n : ℕ} {η : Bool} {f : SpinBridge n η → ℝ} {L M : ℝ}
    (h : bridgeLogBound f L) (hLM : L ≤ M) : bridgeLogBound f M :=
  fun j x y hxy => (h j x y hxy).trans hLM

private theorem bridgeLikelihood_logBound_update {n t : ℕ} {η : Bool} {q L D : ℝ}
    (hn : 0 < n) (hq : 1 < q) (ht : 2 ≤ t)
    (x : SpinBridge n η) (hD : 0 ≤ D) (hNbr : heatBathNeighborLogBound (1 / q) L D)
    (hL : bridgeLogBound (bridgeLikelihood (1 / q) t x) L) :
    bridgeLogBound (bridgeLikelihood (1 / q) (t + 1) x) (2 * D) := by
  cases t with
  | zero => omega
  | succ s =>
    have hr := abs_inverse_lt_one_of_one_lt hq
    have he : bridgeLikelihood (1 / q) (s + 1 + 1) x =
        spinLayerApply (1 / q) (s + 1) (bridgeLikelihood (1 / q) (s + 1) x) :=
      funext fun y => bridgeLikelihood_step hn hq (s + 1) x y
    rw [he]
    exact bridgeLogBound_update hr hD hNbr _ (fun y => bridgeLikelihood_pos hn hr _ ht x y) hL
      (fun y z h => bridgeLikelihood_fixed hn hq s x y z h)

theorem exists_bridgeLikelihood_log_step {q : ℕ} (hq : 2 ≤ q) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ {n t : ℕ} {η : Bool}, 0 < n → 2 ≤ t →
      ∀ (x : SpinBridge n η) (L : ℝ), 0 ≤ L →
        bridgeLogBound (bridgeLikelihood (1 / (q : ℝ)) t x) L →
        bridgeLogBound (bridgeLikelihood (1 / (q : ℝ)) (t + 1) x)
          (min (β * L) (heatBathRate (1 / (q : ℝ)) * Real.exp L * L)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  let r := 1 / (q : ℝ)
  have hr₀ : 0 < r := by
    dsimp [r]
    positivity
  have hr₁ : r < 1 := lt_of_le_of_lt (le_abs_self r) (abs_inverse_lt_one_of_one_lt hq')
  have hr₂ : r ≤ 1 / 2 := by
    have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact one_div_le_one_div_of_le (by norm_num) hq₂
  let a := heatBathOdds r
  have ha : 1 < a := one_lt_heatBathOdds hr₀ hr₁
  have hc : coupling a = r := coupling_heatBathOdds hr₁
  obtain ⟨k, hk₀, hk₁, hk⟩ := exists_heatBathNeighbor_contraction ha
  rw [hc] at hk₁
  refine ⟨2 * k, by positivity, by linarith, ?_⟩
  intro n t η hn ht x L hL hLL
  have hstrict : heatBathNeighborLogBound r L (k * L) := hc ▸ hk L hL
  have hsharp : heatBathNeighborLogBound r L (responseSlope a 1 * Real.exp L * L) :=
    hc ▸ heatBathNeighbor_sharp_bound ha L hL
  have h₁ := bridgeLikelihood_logBound_update hn hq' ht x (mul_nonneg hk₀ hL) hstrict hLL
  have h₂ := bridgeLikelihood_logBound_update hn hq' ht x
    (mul_nonneg (mul_nonneg (responseSlope_nonneg ha one_pos) (Real.exp_pos _).le) hL) hsharp hLL
  have hscale : 2 * (responseSlope a 1 * Real.exp L * L) =
      heatBathRate r * Real.exp L * L := by
    rw [responseSlope_one_eq_mean_coefficient ha, hc]
    unfold heatBathRate
    ring
  rw [hscale] at h₂
  rw [← mul_assoc] at h₁
  intro j y z hyz
  exact le_min (h₁ j y z hyz) (h₂ j y z hyz)

private def logBoundSequence (β γ M : ℝ) : ℕ → ℝ
  | 0 => M
  | k + 1 => min (β * logBoundSequence β γ M k)
      (γ * Real.exp (logBoundSequence β γ M k) * logBoundSequence β γ M k)

theorem exists_bridgeLikelihood_log_decay {q : ℕ} (hq : 2 ≤ q) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} {η : Bool}, 0 < n → ∀ x : SpinBridge n η,
      bridgeLogBound (bridgeLikelihood (1 / (q : ℝ)) 2 x) M →
      ∀ k : ℕ, bridgeLogBound (bridgeLikelihood (1 / (q : ℝ)) (k + 2) x)
        (B * heatBathRate (1 / (q : ℝ)) ^ k) := by
  obtain ⟨β, hβ, hβ₁, hstep⟩ := exists_bridgeLikelihood_log_step hq
  let γ := heatBathRate (1 / (q : ℝ))
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hγ : 0 < γ := heatBathRate_pos (one_div_pos.mpr hq₀)
  let u := logBoundSequence β γ M
  have hu (k : ℕ) : 0 ≤ u k := by
    induction k with
    | zero => exact hM
    | succ k ih =>
      exact le_min (mul_nonneg hβ ih) (mul_nonneg (mul_nonneg hγ.le (Real.exp_pos _).le) ih)
  have hb := sharp_decay_of_geometric_bound u hβ hβ₁ hγ hM hu (le_refl M)
    (fun k => min_le_left _ _) (fun k => min_le_right _ _)
  refine ⟨M * Real.exp (M / (1 - β)), by positivity, ?_⟩
  intro n η hn x hin k
  have hku (j : ℕ) : bridgeLogBound (bridgeLikelihood (1 / (q : ℝ)) (j + 2) x) (u j) := by
    induction j with
    | zero => exact hin
    | succ j ih =>
      rw [show j.succ + 2 = j + 2 + 1 by omega]
      exact hstep hn (by omega) x (u j) (hu j) ih
  exact bridgeLogBound_mono (hku k) (hb k)

end

end PC003844

#print axioms PC003844.exists_bridgeLikelihood_log_step
#print axioms PC003844.exists_bridgeLikelihood_log_decay

/- Single-spin log bounds control the likelihood ratio uniformly over a bridge. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private def mixBridge {n : ℕ} {η : Bool} (S : Finset (Fin (n + 1)))
    (x y : SpinBridge n η) : SpinBridge n η :=
  ⟨fun j => if j ∈ S then y.val j else x.val j, by
    simp [x.property.1, y.property.1], by simp [x.property.2, y.property.2]⟩

theorem bridgeLogBound_all {n : ℕ} {η : Bool} {f : SpinBridge n η → ℝ} {L : ℝ}
    (hf : bridgeLogBound f L) (x y : SpinBridge n η) :
    |Real.log (f y) - Real.log (f x)| ≤ ((n + 1 : ℕ) : ℝ) * L := by
  have h (S : Finset (Fin (n + 1))) :
      |Real.log (f (mixBridge S x y)) - Real.log (f x)| ≤ (S.card : ℝ) * L := by
    induction S using Finset.induction_on with
    | empty =>
      have he : mixBridge ∅ x y = x := by
        apply Subtype.ext
        funext j
        simp [mixBridge]
      simp [he]
    | insert j S hj ih =>
      have hxy : agreeOff j (mixBridge (insert j S) x y).val (mixBridge S x y).val := by
        intro i hi
        simp [mixBridge, hi]
      calc
        _ ≤ |Real.log (f (mixBridge (insert j S) x y)) - Real.log (f (mixBridge S x y))| +
            |Real.log (f (mixBridge S x y)) - Real.log (f x)| := abs_sub_le _ _ _
        _ ≤ L + (S.card : ℝ) * L := add_le_add (hf j _ _ hxy) ih
        _ = _ := by rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]; ring
  have he : mixBridge Finset.univ x y = y := by
    apply Subtype.ext
    funext j
    simp [mixBridge]
  simpa only [he, Finset.card_univ, Fintype.card_fin] using h Finset.univ

theorem uniform_bound_of_log_differences {X : Type} [Fintype X] {f π : X → ℝ} {D : ℝ}
    (hf : ∀ x, 0 < f x) (hπ : ∀ x, 0 ≤ π x)
    (hp : ∑ x, π x = 1) (hn : ∑ x, π x * f x = 1)
    (hlog : ∀ x y, |Real.log (f x) - Real.log (f y)| ≤ D) (x : X) :
    |f x - 1| ≤ Real.exp D - 1 := by
  have hcompare (x y : X) : f x ≤ Real.exp D * f y :=
    ((abs_log_sub_le_iff (hf x) (hf y)).mp (hlog x y)).1
  have hu : f x ≤ Real.exp D := by
    calc
      _ = ∑ y, π y * f x := by rw [← Finset.sum_mul, hp, one_mul]
      _ ≤ ∑ y, π y * (Real.exp D * f y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcompare x y) (hπ y)
      _ = _ := by
        simp only [mul_left_comm (π _) (Real.exp D), ← Finset.mul_sum, hn, mul_one]
  have hl : (1 : ℝ) ≤ Real.exp D * f x := by
    calc
      _ = ∑ y, π y * f y := hn.symm
      _ ≤ ∑ y, π y * (Real.exp D * f x) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcompare y x) (hπ y)
      _ = _ := by rw [← Finset.sum_mul, hp, one_mul]
  have hl' : Real.exp (-D) ≤ f x := by
    rw [Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (Real.exp_pos D)).mpr (by simpa only [mul_comm] using hl)
  apply abs_le.mpr
  constructor
  · linarith [Real.add_one_le_exp D, Real.add_one_le_exp (-D)]
  · linarith

theorem exists_bridgeLikelihood_uniform_decay {q : ℕ} (hq : 2 ≤ q) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} {η : Bool}, 0 < n →
      ∀ x : SpinBridge n η,
        bridgeLogBound (bridgeLikelihood (1 / (q : ℝ)) 2 x) M →
          ∀ (t : ℕ), 2 ≤ t → ∀ y : SpinBridge n η,
            |bridgeLikelihood (1 / (q : ℝ)) t x y - 1| ≤
              Real.exp (B * (n : ℝ) * heatBathRate (1 / (q : ℝ)) ^ t) - 1 := by
  obtain ⟨B₀, hB₀, hdecay⟩ := exists_bridgeLikelihood_log_decay hq M hM
  let r := 1 / (q : ℝ)
  let γ := heatBathRate r
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq'
  have hγ : 0 < γ := heatBathRate_pos (one_div_pos.mpr (by linarith))
  let B := 2 * B₀ / γ ^ 2
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro n η hn x hi t ht y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  let f := bridgeLikelihood r (2 + k) x
  have hL : bridgeLogBound f (B₀ * γ ^ k) := by
    rw [show f = bridgeLikelihood r (k + 2) x by simp [f, Nat.add_comm]]
    exact hdecay hn x hi k
  have hnum : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show n + 1 ≤ 2 * n by omega)
  have hscale : B * (n : ℝ) * γ ^ (2 + k) = (2 * (n : ℝ)) * (B₀ * γ ^ k) := by
    rw [pow_add]
    dsimp [B]
    field_simp [hγ.ne']
  have hlog (u v : SpinBridge n η) :
      |Real.log (f u) - Real.log (f v)| ≤ B * (n : ℝ) * γ ^ (2 + k) := by
    rw [hscale]
    exact (bridgeLogBound_all hL v u).trans
      (mul_le_mul_of_nonneg_right hnum (mul_nonneg hB₀ (pow_nonneg hγ.le _)))
  exact uniform_bound_of_log_differences (fun z => bridgeLikelihood_pos hn hr _ ht x z)
    (fun z => (spinBridgeWeight_pos hr hn z).le) (spinBridgeWeight_sum hn hq)
    (bridgeLikelihood_normalization hn hr _ x) hlog y

end

end PC003844

#print axioms PC003844.bridgeLogBound_all
#print axioms PC003844.uniform_bound_of_log_differences
#print axioms PC003844.exists_bridgeLikelihood_uniform_decay

/- A size-independent log-oscillation bound after the first two layers. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private def logRadius {A : Type} [Fintype A] (w : A → ℝ) : ℝ := ∑ a, |Real.log (w a)|

private theorem logRadius_nonneg {A : Type} [Fintype A] (w : A → ℝ) : 0 ≤ logRadius w :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private theorem abs_log_sub_le_logRadius {A : Type} [Fintype A] (w : A → ℝ) (a b : A) :
    |Real.log (w a) - Real.log (w b)| ≤ 2 * logRadius w := by
  have h (c : A) : |Real.log (w c)| ≤ logRadius w :=
    Finset.single_le_sum (f := fun d => |Real.log (w d)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  calc
    _ ≤ |Real.log (w a)| + |Real.log (w b)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (Real.log (w a)) 0 (Real.log (w b))
    _ ≤ _ := by linarith [h a, h b]

private theorem abs_log_prod_sub_le_of_support {I : Type} [Fintype I]
    {p q : I → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (S : Finset I) (C : ℝ) (hout : ∀ i ∉ S, p i = q i)
    (hlog : ∀ i ∈ S, |Real.log (p i) - Real.log (q i)| ≤ C) :
    |Real.log (∏ i, p i) - Real.log (∏ i, q i)| ≤ (S.card : ℝ) * C := by
  rw [Real.log_prod (fun i _ => (hp i).ne'), Real.log_prod (fun i _ => (hq i).ne'),
    ← Finset.sum_sub_distrib]
  have hs : (∑ i ∈ S, (Real.log (p i) - Real.log (q i))) =
      ∑ i, (Real.log (p i) - Real.log (q i)) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hout i hi, sub_self]
  rw [← hs]
  calc
    _ ≤ ∑ i ∈ S, |Real.log (p i) - Real.log (q i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, C := Finset.sum_le_sum hlog
    _ = _ := by simp

private def heatBathLogRadius (r : ℝ) : ℝ :=
  logRadius (fun a : Bool × Bool × Bool => heatBath r a.1 a.2.1 a.2.2)

private def edgeLogRadius (r : ℝ) : ℝ :=
  logRadius (fun a : Bool × Bool => edgeStep r a.1 a.2)

def initialBridgeLogBound (r : ℝ) : ℝ := 8 * heatBathLogRadius r + 4 * edgeLogRadius r

theorem initialBridgeLogBound_nonneg (r : ℝ) : 0 ≤ initialBridgeLogBound r :=
  add_nonneg (mul_nonneg (by norm_num) (logRadius_nonneg _))
    (mul_nonneg (by norm_num) (logRadius_nonneg _))

private def midpointBonds {n : ℕ} (s : ℕ) (j : Fin (n + 1)) : Finset (Bond n s) :=
  Finset.univ.filter fun b => b.val.succ = j

private theorem card_midpointBonds {n s : ℕ} (j : Fin (n + 1)) :
    (midpointBonds s j).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  exact Subtype.ext ((Fin.succ_injective _) ((Finset.mem_filter.mp ha).2.trans
    (Finset.mem_filter.mp hb).2.symm))

private def touchingLinks {n : ℕ} (j : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.castSucc = j ∨ i.succ = j

private theorem card_touchingLinks {n : ℕ} (j : Fin (n + 1)) : (touchingLinks j).card ≤ 2 := by
  let A := (Finset.univ : Finset (Fin n)).filter fun i => i.castSucc = j
  let B := (Finset.univ : Finset (Fin n)).filter fun i => i.succ = j
  have he : touchingLinks j = A ∪ B := by ext i; simp [touchingLinks, A, B]
  have hA : A.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    have h : (a.castSucc : Fin (n + 1)) = b.castSucc :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    exact Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) h)
  have hB : B.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    exact (Fin.succ_injective _) ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  rw [he]
  exact (Finset.card_union_le A B).trans (by omega)

private theorem twoLayerIntermediate_agreeOff {n : ℕ} {η : Bool}
    (i : Fin (n + 1)) (x y z : SpinBridge n η) (h : agreeOff i y.val z.val) :
    agreeOff i (twoLayerIntermediate x y).val (twoLayerIntermediate x z).val := by
  intro j hj
  change fillMidpoints 0 x.val (fun b => y.val b.val.succ) j =
    fillMidpoints 0 x.val (fun b => z.val b.val.succ) j
  by_cases he : updatedVertex 0 j
  · obtain ⟨b, rfl⟩ := he
    rw [fillMidpoints_bond, fillMidpoints_bond]
    exact h _ hj
  · rw [fillMidpoints_fixed _ _ _ he, fillMidpoints_fixed _ _ _ he]

theorem bridgeLikelihood_two_logBound {n : ℕ} {η : Bool} {r : ℝ}
    (hn : 0 < n) (hr : |r| < 1) (x : SpinBridge n η) :
    bridgeLogBound (bridgeLikelihood r 2 x) (initialBridgeLogBound r) := by
  let p₀ (v : SpinBridge n η) (b : Bond n 0) :=
    heatBath r (x.val b.val.castSucc) (x.val (rightSite b).succ) (v.val b.val.succ)
  let p₁ (v : SpinBridge n η) (b : Bond n 1) :=
    heatBath r ((twoLayerIntermediate x v).val b.val.castSucc)
      ((twoLayerIntermediate x v).val (rightSite b).succ) (v.val b.val.succ)
  let e (v : SpinBridge n η) (i : Fin n) := edgeStep r (v.val i.castSucc) (v.val i.succ)
  let P₀ (v : SpinBridge n η) := ∏ b, p₀ v b
  let P₁ (v : SpinBridge n η) := ∏ b, p₁ v b
  let W (v : SpinBridge n η) := ∏ i, e v i
  let Z := edgeStep (r ^ n) true η
  have hZ : 0 < Z := edgeStep_pos (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr (Nat.ne_of_gt hn)) _ _
  have hp₀ (v : SpinBridge n η) (b : Bond n 0) : 0 < p₀ v b := heatBath_pos hr _ _ _
  have hp₁ (v : SpinBridge n η) (b : Bond n 1) : 0 < p₁ v b := heatBath_pos hr _ _ _
  have he (v : SpinBridge n η) (i : Fin n) : 0 < e v i := edgeStep_pos hr _ _
  have hform (v : SpinBridge n η) : Real.log (bridgeLikelihood r 2 x v) =
      Real.log (P₁ v) + Real.log (P₀ v) - Real.log (W v) + Real.log Z := by
    let m := twoLayerIntermediate x v
    obtain ⟨h₀, h₁⟩ := (twoLayerIntermediate_iff x v m).mpr rfl
    have hK₀ : spinLayerKernel r 0 x.val m.val = P₀ v := by
      unfold sameExterior at h₀
      rw [spinLayerKernel, ite_eq_left h₀]
      apply Finset.prod_congr rfl
      intro b _
      change heatBath r (x.val b.val.castSucc) (x.val (rightSite b).succ)
        (fillMidpoints 0 x.val (fun a => v.val a.val.succ) b.val.succ) = p₀ v b
      rw [fillMidpoints_bond]
    have hK₁ : spinLayerKernel r 1 m.val v.val = P₁ v := by
      unfold sameExterior at h₁
      rw [spinLayerKernel, ite_eq_left h₁]
    have hW : spinBridgeWeight r v = W v / Z := rfl
    have h₀' : 0 < P₀ v := Finset.prod_pos fun b _ => hp₀ v b
    have h₁' : 0 < P₁ v := Finset.prod_pos fun b _ => hp₁ v b
    have hw' : 0 < W v := Finset.prod_pos fun i _ => he v i
    unfold bridgeLikelihood
    rw [spinBridgeCircuit_two, hK₀, hK₁, hW, Real.log_div (mul_pos h₁' h₀').ne'
      (div_pos hw' hZ).ne', Real.log_mul h₁'.ne' h₀'.ne', Real.log_div hw'.ne' hZ.ne']
    ring
  intro j y z hyz
  have hm := twoLayerIntermediate_agreeOff j x y z hyz
  have h₀ : |Real.log (P₀ y) - Real.log (P₀ z)| ≤ 2 * heatBathLogRadius r := by
    refine (abs_log_prod_sub_le_of_support (hp₀ y) (hp₀ z) (midpointBonds 0 j)
      (2 * heatBathLogRadius r) ?_ ?_).trans ?_
    · intro b hb
      have hne : b.val.succ ≠ j := by simpa [midpointBonds] using hb
      simp only [p₀, hyz _ hne]
    · intro b _
      exact abs_log_sub_le_logRadius (fun a : Bool × Bool × Bool => heatBath r a.1 a.2.1 a.2.2)
        (x.val b.val.castSucc, x.val (rightSite b).succ, y.val b.val.succ)
        (x.val b.val.castSucc, x.val (rightSite b).succ, z.val b.val.succ)
    · have hd : 0 ≤ 2 * heatBathLogRadius r := mul_nonneg (by norm_num) (logRadius_nonneg _)
      have hc : ((midpointBonds 0 j).card : ℝ) ≤ 1 := by exact_mod_cast card_midpointBonds (s := 0) j
      calc
        _ ≤ 1 * (2 * heatBathLogRadius r) := mul_le_mul_of_nonneg_right hc hd
        _ = _ := one_mul _
  have h₁ : |Real.log (P₁ y) - Real.log (P₁ z)| ≤ 3 * (2 * heatBathLogRadius r) := by
    let S := touchingBonds 1 j ∪ midpointBonds 1 j
    have hS : S.card ≤ 3 :=
      (Finset.card_union_le _ _).trans (by
        have ha := card_touchingBonds_le_two (s := 1) j
        have hb := card_midpointBonds (s := 1) j
        omega)
    refine (abs_log_prod_sub_le_of_support (hp₁ y) (hp₁ z) S
      (2 * heatBathLogRadius r) ?_ ?_).trans ?_
    · intro b hb
      have hs : ¬(b.val.castSucc = j ∨ (rightSite b).succ = j) ∧ b.val.succ ≠ j := by
        simpa [S, touchingBonds, midpointBonds, not_or] using hb
      simp only [p₁, hm _ (fun h => hs.1 (Or.inl h)), hm _ (fun h => hs.1 (Or.inr h)),
        hyz _ hs.2]
    · intro b _
      exact abs_log_sub_le_logRadius (fun a : Bool × Bool × Bool => heatBath r a.1 a.2.1 a.2.2)
        ((twoLayerIntermediate x y).val b.val.castSucc,
          (twoLayerIntermediate x y).val (rightSite b).succ, y.val b.val.succ)
        ((twoLayerIntermediate x z).val b.val.castSucc,
          (twoLayerIntermediate x z).val (rightSite b).succ, z.val b.val.succ)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS)
        (mul_nonneg (by norm_num) (logRadius_nonneg _ : 0 ≤ heatBathLogRadius r))
  have hw : |Real.log (W y) - Real.log (W z)| ≤ 2 * (2 * edgeLogRadius r) := by
    refine (abs_log_prod_sub_le_of_support (he y) (he z) (touchingLinks j)
      (2 * edgeLogRadius r) ?_ ?_).trans ?_
    · intro i hi
      have hn : ¬(i.castSucc = j ∨ i.succ = j) := by simpa [touchingLinks] using hi
      simp only [e, hyz _ (fun h => hn (Or.inl h)), hyz _ (fun h => hn (Or.inr h))]
    · intro i _
      exact abs_log_sub_le_logRadius (fun a : Bool × Bool => edgeStep r a.1 a.2)
        (y.val i.castSucc, y.val i.succ) (z.val i.castSucc, z.val i.succ)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touchingLinks j)
        (mul_nonneg (by norm_num) (logRadius_nonneg _ : 0 ≤ edgeLogRadius r))
  rw [hform y, hform z]
  rw [show Real.log (P₁ y) + Real.log (P₀ y) - Real.log (W y) + Real.log Z -
    (Real.log (P₁ z) + Real.log (P₀ z) - Real.log (W z) + Real.log Z) =
    ((Real.log (P₁ y) - Real.log (P₁ z)) + (Real.log (P₀ y) - Real.log (P₀ z))) -
      (Real.log (W y) - Real.log (W z)) by ring]
  calc
    _ ≤ |(Real.log (P₁ y) - Real.log (P₁ z)) + (Real.log (P₀ y) - Real.log (P₀ z))| +
          |Real.log (W y) - Real.log (W z)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
        ((Real.log (P₁ y) - Real.log (P₁ z)) + (Real.log (P₀ y) - Real.log (P₀ z))) 0
          (Real.log (W y) - Real.log (W z))
    _ ≤ initialBridgeLogBound r := by
      have ha := abs_add_le (Real.log (P₁ y) - Real.log (P₁ z))
        (Real.log (P₀ y) - Real.log (P₀ z))
      unfold initialBridgeLogBound
      linarith

end

end PC003844

#print axioms PC003844.initialBridgeLogBound_nonneg
#print axioms PC003844.bridgeLikelihood_two_logBound

/- Relative control of the bridge likelihood gives the registered Choi inequalities. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical ComplexOrder

private theorem related_signs_as_bridges {n : ℕ} (τ σ : SignConfig n)
    (h : chainSpin τ = chainSpin σ) :
    ∃ η : Bool, ∃ x y : SpinBridge n η, pathLinks x.val = σ ∧ pathLinks y.val = τ := by
  have hs : ∃ η : Bool, chainSpin σ = spin η := by
    rcases chainSpin_sign σ with hp | hm
    · exact ⟨true, hp⟩
    · exact ⟨false, hm⟩
  obtain ⟨η, hs⟩ := hs
  refine ⟨η, parityBridgeEquiv n η ⟨σ, hs⟩, parityBridgeEquiv n η ⟨τ, h.trans hs⟩, ?_, ?_⟩
  · exact pathLinks_parityPath σ
  · exact pathLinks_parityPath τ

theorem isRelativeTwoDesign_of_bridgeLikelihood {n q t : ℕ} {δ : ℝ}
    (hn : 0 < n) (he : Even n) (hq : 2 ≤ q) (ht : 0 < t)
    (h : ∀ (η : Bool) (x y : SpinBridge n η),
      |bridgeLikelihood (1 / (q : ℝ)) t x y - 1| ≤ δ) :
    IsRelativeTwoDesign n q t δ := by
  let P (p : SignConfig n × SignConfig n) : ChoiMatrix (BasisWord n q) := signChoiBlock p.1 p.2
  let U (p : SignConfig n × SignConfig n) : ℝ :=
    (circuitSignTransition n q t p.1 p.2 / (siteDimension q p.1 : ℂ)).re
  let V (p : SignConfig n × SignConfig n) : ℝ := haarSectorWeight q p.1 p.2
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq₀ : q ≠ 0 := by omega
  have hq₀' : (q : ℝ) ≠ 0 := by exact_mod_cast hq₀
  have hcoeff (τ σ : SignConfig n) :
      (U (τ, σ) : ℂ) = circuitSignTransition n q t τ σ / (siteDimension q τ : ℂ) ∧
        |U (τ, σ) - V (τ, σ)| ≤ δ * V (τ, σ) := by
    by_cases hs : chainSpin τ = chainSpin σ
    · obtain ⟨η, x, y, hx, hy⟩ := related_signs_as_bridges τ σ hs
      have hK := circuitSignTransition_eq_spinBridgeCircuit (t := t) hq₀ x y
      rw [hx, hy] at hK
      let d := swapDimension ((q : ℝ) ^ n) η
      have hd : 0 < d := swapDimension_pos (one_lt_pow₀ hq' (Nat.ne_of_gt hn)) η
      have hτ : 0 < siteDimension q τ := siteDimension_pos hq' τ
      have hV : V (τ, σ) = d⁻¹ := by
        have hphase := spin_pathLinks_end x
        rw [hx] at hphase
        simp only [V, haarSectorWeight, hs, ite_true, parityDimension, hphase, d, swapDimension]
      have hπ := spinBridgeWeight_eq_dimension hq₀' y
      rw [hy] at hπ
      have hU : U (τ, σ) = bridgeLikelihood (1 / (q : ℝ)) t x y * V (τ, σ) := by
        simp only [U, hK, ← Complex.ofReal_div, Complex.ofReal_re, bridgeLikelihood, hπ, hV, d]
        field_simp [hτ.ne', (show swapDimension ((q : ℝ) ^ n) η ≠ 0 from hd.ne')]
      constructor
      · simp only [U, hK, ← Complex.ofReal_div, Complex.ofReal_re]
      · rw [hU, ← sub_one_mul, abs_mul, hV, abs_of_nonneg (inv_nonneg.mpr hd.le)]
        exact mul_le_mul_of_nonneg_right (h η x y) (inv_nonneg.mpr hd.le)
    · have hz : circuitSignTransition n q t τ σ = 0 :=
        circuitSignTransition_zero_cross_sector τ σ hs
      simp [U, V, haarSectorWeight, hs, hz]
  have hCircuit : brickworkChoi n q t = weightedBlocks P U := by
    ext x y
    obtain ⟨a, i⟩ := x
    obtain ⟨b, j⟩ := y
    rw [registered_brickworkChoi_block_entry hq he ht]
    simp only [weightedBlocks, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Fintype.sum_prod_type, P, (hcoeff _ _).1]
  have hHaar : haarChoi n q = weightedBlocks P V := by
    ext x y
    obtain ⟨a, i⟩ := x
    obtain ⟨b, j⟩ := y
    rw [registered_haarChoi_block_entry hn hq]
    simp only [weightedBlocks, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Fintype.sum_prod_type, P, V]
  unfold IsRelativeTwoDesign
  rw [hCircuit, hHaar]
  exact relative_weightedBlocks P (fun p => signChoiBlock_posSemidef p.1 p.2)
    U V δ (fun p => (hcoeff p.1 p.2).2)

end

end PC003844

#print axioms PC003844.isRelativeTwoDesign_of_bridgeLikelihood

/- The registered logarithmic-depth result from geometric relative mixing. -/
namespace PC003844

noncomputable section

open scoped Nat

private theorem exp_half_le_one_add {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    Real.exp (δ / 2) - 1 ≤ δ := by
  have hpos : 0 < 1 + δ := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hδratio : δ / 2 ≤ δ / (1 + δ) :=
    div_le_div_of_nonneg_left hδ.le hpos (by linarith)
  have heq : (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) := by
    field_simp [hpos.ne']
    ring
  rw [heq] at hlog
  have he := Real.exp_le_exp.mpr (hδratio.trans (by linarith : δ / (1 + δ) ≤ Real.log (1 + δ)))
  rw [Real.exp_log hpos] at he
  linarith

private theorem logarithmic_time_of_geometric {B γ : ℝ} (hB : 0 ≤ B)
    (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ t : ℕ, 2 ≤ t ∧ (t : ℝ) ≤ K * Real.log ((n : ℝ) / δ) ∧ B * (n : ℝ) * γ ^ t ≤ δ / 2 := by
  let A := 2 * B + 1
  let d := -Real.log γ
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA₀ : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hγ hγ₁)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := (Real.log A / Real.log 2 + 1) / d + 3 / Real.log 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro n hn δ hδ hδ₁
  let L := Real.log ((n : ℝ) / δ)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hrat : (2 : ℝ) ≤ (n : ℝ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hrat₀ : 0 < (n : ℝ) / δ := by linarith
  have hL : Real.log 2 ≤ L := (Real.log_le_log_iff (by norm_num) hrat₀).mpr hrat
  have hL₀ : 0 < L := hlog2.trans_le hL
  let u := (Real.log A + L) / d
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let t := ⌈u⌉₊ + 2
  refine ⟨t, by dsimp [t]; omega, ?_, ?_⟩
  · have hceil := Nat.ceil_lt_add_one hu
    have hA_L : Real.log A ≤ (Real.log A / Real.log 2) * L := by
      calc
        _ = (Real.log A / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hL (div_nonneg hlogA hlog2.le)
    have h3_L : (3 : ℝ) ≤ (3 / Real.log 2) * L := by
      calc
        _ = (3 / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
    calc
      (t : ℝ) ≤ u + 3 := by
        dsimp [t]
        push_cast
        linarith
      _ ≤ (Real.log A / Real.log 2 * L + L) / d + (3 / Real.log 2) * L :=
        add_le_add (div_le_div_of_nonneg_right (by linarith [hA_L]) hd.le) h3_L
      _ = K * L := by dsimp [K]; ring
  · have hut : u ≤ (t : ℝ) := (Nat.le_ceil u).trans (by dsimp [t]; push_cast; linarith)
    have hexp' : Real.log A + L + (t : ℝ) * Real.log γ ≤ 0 := by
      have hh := (div_le_iff₀ hd).mp hut
      dsimp [d] at hh
      linarith
    have hexp := Real.exp_le_exp.mpr hexp'
    rw [Real.exp_zero, Real.exp_add, Real.exp_add, Real.exp_log hA₀, Real.exp_nat_mul,
      Real.exp_log hγ] at hexp
    change A * Real.exp (Real.log ((n : ℝ) / δ)) * γ ^ t ≤ 1 at hexp
    rw [Real.exp_log hrat₀] at hexp
    have hscale : A * ((n : ℝ) / δ) * γ ^ t * δ = A * (n : ℝ) * γ ^ t := by
      field_simp [hδ.ne']
    have hbd := mul_le_mul_of_nonneg_right hexp hδ.le
    rw [hscale, one_mul] at hbd
    apply (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
    calc
      _ = (2 * B) * ((n : ℝ) * γ ^ t) := by ring
      _ ≤ A * ((n : ℝ) * γ ^ t) :=
        mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (by positivity)
      _ ≤ δ := by simpa only [← mul_assoc] using hbd

theorem logarithmic_depth_relative_two_design :
    ∀ q : ℕ, 2 ≤ q → ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, 2 ≤ n → Even n → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ t : ℕ, (t : ℝ) ≤ K * Real.log ((n : ℝ) / δ) ∧ IsRelativeTwoDesign n q t δ := by
  intro q hq
  let r := 1 / (q : ℝ)
  let γ := heatBathRate r
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq'
  have hγ : 0 < γ := heatBathRate_pos (one_div_pos.mpr (by linarith))
  have hγ₁ : γ < 1 := heatBathRate_lt_one ((le_abs_self r).trans_lt hr)
  obtain ⟨B, hB, hdecay⟩ := exists_bridgeLikelihood_uniform_decay hq (initialBridgeLogBound r)
    (initialBridgeLogBound_nonneg r)
  obtain ⟨K, hK, hdepth⟩ := logarithmic_time_of_geometric hB hγ hγ₁
  refine ⟨K, hK, fun n hn he δ hδ hδ₁ => ?_⟩
  have hn₀ : 0 < n := by omega
  obtain ⟨t, ht, htime, herror⟩ := hdepth n hn δ hδ hδ₁
  refine ⟨t, htime, isRelativeTwoDesign_of_bridgeLikelihood hn₀ he hq (by omega) ?_⟩
  intro η x y
  calc
    _ ≤ Real.exp (B * ↑n * γ ^ t) - 1 := hdecay hn₀ x (bridgeLikelihood_two_logBound hn₀ hr x) t ht y
    _ ≤ Real.exp (δ / 2) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr herror) 1
    _ ≤ δ := exp_half_le_one_add hδ hδ₁

end

end PC003844

#print axioms PC003844.logarithmic_depth_relative_two_design

/- The two-site chain and the depth-zero boundary of the registered implication. -/
namespace PC003844

noncomputable section

open MeasureTheory
open scoped BigOperators Classical

private def twoSiteEquilibrium (r : ℝ) (η : Bool) : Matrix (SpinBridge 2 η) (SpinBridge 2 η) ℝ :=
  fun y _ => spinBridgeWeight r y

private theorem spinBridgeWeight_two {η : Bool} (r : ℝ) (y : SpinBridge 2 η) :
    spinBridgeWeight r y = heatBath r true η (y.val 1) := by
  unfold spinBridgeWeight heatBath
  rw [Fin.prod_univ_two]
  have h₀ : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h₁ : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have h₂ : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have h₃ : (1 : Fin 2).succ = Fin.last 2 := rfl
  simp only [h₀, h₁, h₂, h₃, y.property.1, y.property.2]

private theorem spinBridgeStep_two (r : ℝ) (η : Bool) (s : ℕ) :
    spinBridgeStep (n := 2) (η := η) r s = if s % 2 = 0 then twoSiteEquilibrium r η else 1 := by
  classical
  ext y x
  by_cases hs : s % 2 = 0
  · rw [ite_eq_left hs]
    let b : Bond 2 s := ⟨0, by decide, hs.symm⟩
    have hext : ∀ j : Fin 3, ¬updatedVertex s j → x.val j = y.val j := by
      intro j hj
      fin_cases j
      · exact x.property.1.trans y.property.1.symm
      · exact (hj ⟨b, rfl⟩).elim
      · exact x.property.2.trans y.property.2.symm
    change spinLayerKernel r s x.val y.val = spinBridgeWeight r y
    rw [spinLayerKernel, ite_eq_left hext, Finset.prod_eq_single b, spinBridgeWeight_two]
    · change heatBath r (x.val 0) (x.val (Fin.last 2)) (y.val 1) = _
      rw [x.property.1, x.property.2]
    · intro a _ ha
      exact (ha (Subtype.ext (Fin.ext (by have h := a.property.1; exact Nat.eq_zero_of_le_zero (by omega))))).elim
    · simp
  · rw [ite_eq_right hs]
    have hb (a : Bond 2 s) : False := by
      have hval : a.val.val = 0 := by
        have h := a.property.1
        omega
      have hp := a.property.2
      rw [hval] at hp
      exact hs hp.symm
    have : IsEmpty (Bond 2 s) := ⟨hb⟩
    have hnone (j : Fin 3) : ¬updatedVertex s j := fun h => hb h.choose
    have hiff : (∀ j : Fin 3, ¬updatedVertex s j → x.val j = y.val j) ↔ y = x := by
      constructor
      · intro h
        exact Subtype.ext (funext fun j => (h j (hnone j)).symm)
      · rintro rfl
        intro j _
        rfl
    change spinLayerKernel r s x.val y.val = (1 : Matrix (SpinBridge 2 η) (SpinBridge 2 η) ℝ) y x
    by_cases hxy : y = x
    · rw [spinLayerKernel, ite_eq_left (hiff.mpr hxy), Fintype.prod_empty (ι := Bond 2 s)]
      simp [Matrix.one_apply, hxy]
    · rw [spinLayerKernel, ite_eq_right (mt hiff.mp hxy)]
      simp [hxy]

theorem spinBridgeCircuit_two_site {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t) (η : Bool) :
    spinBridgeCircuit 2 η (1 / (q : ℝ)) t = twoSiteEquilibrium (1 / (q : ℝ)) η := by
  let r := 1 / (q : ℝ)
  let M := twoSiteEquilibrium r η
  have hM : M * M = M := by
    ext y x
    rw [Matrix.mul_apply]
    change (∑ z : SpinBridge 2 η, spinBridgeWeight r y * spinBridgeWeight r z) = spinBridgeWeight r y
    rw [← Finset.mul_sum, spinBridgeWeight_sum (by decide) hq, mul_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
  clear ht
  induction k with
  | zero =>
    rw [Nat.add_zero, spinBridgeCircuit_succ 2 η r 0, spinBridgeCircuit_zero, mul_one, spinBridgeStep_two]
    rfl
  | succ k ih =>
    rw [Nat.add_succ, spinBridgeCircuit_succ, ih, spinBridgeStep_two]
    split_ifs
    · exact hM
    · exact one_mul M

theorem isRelativeTwoDesign_two_site {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t) :
    IsRelativeTwoDesign 2 q t 0 := by
  apply isRelativeTwoDesign_of_bridgeLikelihood (by decide) (by decide) hq ht
  intro η x y
  unfold bridgeLikelihood
  rw [spinBridgeCircuit_two_site hq ht]
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hp := spinBridgeWeight_pos (abs_inverse_lt_one_of_one_lt hq') (by decide) y
  simp only [twoSiteEquilibrium, div_self hp.ne', sub_self, abs_zero, le_refl]

theorem collisionMoment_depth_zero (n q : ℕ) (hq : 0 < q) :
    collisionMoment n q 0 hq = 1 := by
  unfold collisionMoment
  simp [circuit]

theorem collisionMoment_pos_depth_of_small_excess {n q t : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hε : 0 < ε) (hε₁ : ε < 1)
    (h : collisionMoment n q t (by omega) ≤ (1 + ε) * haarCollision n q) : 0 < t := by
  by_contra! ht
  have ht₀ : t = 0 := by omega
  subst t
  rw [collisionMoment_depth_zero] at h
  have hD : 4 ≤ ((q ^ n : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ q ^ n from
      (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) hn))
  have hmin : 0 < ((q ^ n : ℕ) : ℝ) * (((q ^ n : ℕ) : ℝ) + 1) := by
    exact mul_pos (by linarith) (by linarith)
  have ha : haarCollision n q ≤ 1 / 10 := by
    unfold haarCollision
    apply (div_le_iff₀ hmin).mpr
    nlinarith
  have h' := h.trans (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 + ε))
  linarith

end

end PC003844

#print axioms PC003844.isRelativeTwoDesign_two_site
#print axioms PC003844.collisionMoment_pos_depth_of_small_excess

/- Conditioning the independent link law produces the bridge probability. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

def independentLinkWeight {n : ℕ} (r : ℝ) (σ : SignConfig n) : ℝ :=
  ∏ i : Fin n, edgeStep r true (σ i)

theorem independentLinkWeight_sum (n : ℕ) (r : ℝ) :
    ∑ σ : SignConfig n, independentLinkWeight r σ = 1 := by
  unfold independentLinkWeight
  erw [← Fintype.prod_sum (fun (_ : Fin n) (c : Bool) => edgeStep r true c)]
  simp only [sum_edgeStep, Finset.prod_const_one]

private theorem edgeStep_true_multiplySign (r : ℝ) (a b : Bool) :
    edgeStep r true (multiplySign a b) = edgeStep r a b := by
  simp only [edgeStep, edgeWeight, spin_multiplySign, show spin true = 1 from rfl, mul_one]
  ring

theorem spinBridgeWeight_independent {n : ℕ} {η : Bool} (r : ℝ) (x : SpinBridge n η) :
    spinBridgeWeight r x = independentLinkWeight r (pathLinks x.val) / edgeStep (r ^ n) true η := by
  simp only [spinBridgeWeight, independentLinkWeight, pathLinks, edgeStep_true_multiplySign]

theorem spinBridgeWeight_lower_atom {n : ℕ} {η : Bool} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hn : 0 < n) (x : SpinBridge n η) :
    ((1 - r) / 2) ^ n ≤ spinBridgeWeight r x := by
  have hR : |r| < 1 := by rwa [abs_of_nonneg hr]
  have hpow : |r ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) hR (Nat.ne_of_gt hn)
  have hpos := edgeStep_pos hpow true η
  have hupper : edgeStep (r ^ n) true η ≤ 1 := by
    have hp : r ^ n ≤ 1 := pow_le_one₀ hr hr₁.le
    have hnp : 0 ≤ r ^ n := pow_nonneg hr n
    cases η <;> simp [edgeStep, edgeWeight, spin] <;> linarith
  have he (c : Bool) : (1 - r) / 2 ≤ edgeStep r true c := by
    cases c <;> simp [edgeStep, edgeWeight, spin] <;> linarith
  rw [spinBridgeWeight_independent]
  apply (le_div_iff₀ hpos).mpr
  calc
    _ ≤ ((1 - r) / 2) ^ n := mul_le_of_le_one_right (pow_nonneg (by linarith) _) hupper
    _ = ∏ _ : Fin n, (1 - r) / 2 := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun _ _ => he _)

theorem plusBridge_expectation_le_two_independent {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (f : SignConfig n → ℝ) (hf : ∀ σ, 0 ≤ f σ) (hr₁ : r < 1) :
    (∑ y : SpinBridge n true, spinBridgeWeight r y * f (pathLinks y.val)) ≤
      2 * ∑ σ : SignConfig n, independentLinkWeight r σ * f σ := by
  let H (σ : SignConfig n) := independentLinkWeight r σ * f σ
  let p (σ : SignConfig n) := chainSpin σ = spin true
  let d := edgeStep (r ^ n) true true
  have hd : (1 / 2 : ℝ) ≤ d := by
    have h := pow_nonneg hr n
    simp [d, edgeStep, edgeWeight, spin]
    linarith
  have hd₀ : 0 < d := by linarith
  have hH (σ : SignConfig n) : 0 ≤ H σ := by
    have habs : |r| < 1 := by rwa [abs_of_nonneg hr]
    exact mul_nonneg (Finset.prod_nonneg (fun _ _ => (edgeStep_pos habs _ _).le)) (hf σ)
  have hpart : (∑ σ : {σ : SignConfig n // p σ}, H σ.val) ≤ ∑ σ : SignConfig n, H σ := by
    rw [← Fintype.sum_subtype_add_sum_subtype p H]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun σ _ => hH σ.val)
  calc
    _ = (∑ σ : {σ : SignConfig n // p σ}, H σ.val) / d := by
      rw [Finset.sum_div]
      apply Fintype.sum_equiv (parityBridgeEquiv n true).symm
      intro y
      rw [spinBridgeWeight_independent]
      change independentLinkWeight r (pathLinks y.val) / d * f (pathLinks y.val) =
        independentLinkWeight r (pathLinks y.val) * f (pathLinks y.val) / d
      ring
    _ ≤ (∑ σ : SignConfig n, H σ) / d := div_le_div_of_nonneg_right hpart hd₀.le
    _ ≤ _ := by
      apply (div_le_iff₀ hd₀).mpr
      have hsum : 0 ≤ ∑ σ : SignConfig n, H σ := Finset.sum_nonneg fun σ _ => hH σ
      have hh := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * d) hsum
      dsimp [H] at hh ⊢
      nlinarith

end

end PC003844

#print axioms PC003844.spinBridgeWeight_lower_atom
#print axioms PC003844.plusBridge_expectation_le_two_independent

/- First and second spin moments under the unconditioned path law. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private def prefixLinks (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

private theorem prefixLinks_succ {n k : ℕ} (hk : k < n) :
    prefixLinks n (k + 1) = insert (⟨k, hk⟩ : Fin n) (prefixLinks n k) := by
  ext i
  simp only [prefixLinks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem prefixLinks_card {n k : ℕ} (hk : k ≤ n) : (prefixLinks n k).card = k := by
  induction k with
  | zero => simp [prefixLinks]
  | succ k ih =>
    have hkn : k < n := by omega
    rw [prefixLinks_succ hkn, Finset.card_insert_of_notMem (by simp [prefixLinks]), ih (by omega)]

private theorem spin_prefixParity_prefixLinks {n k : ℕ} (hk : k ≤ n) (σ : SignConfig n) :
    spin (prefixParity σ k) = ∏ i ∈ prefixLinks n k, spin (σ i) := by
  induction k with
  | zero => simp [prefixLinks, spin]
  | succ k ih =>
    have hkn : k < n := by omega
    rw [prefixParity_succ σ (⟨k, hkn⟩ : Fin n), spin_multiplySign,
      prefixLinks_succ hkn, Finset.prod_insert (by simp [prefixLinks]), ih (by omega)]
    exact mul_comm _ _

private theorem edgeStep_mean (r : ℝ) : (∑ c : Bool, edgeStep r true c * spin c) = r := by
  simp [edgeStep, edgeWeight, spin]
  ring

theorem independentLink_product_mean {n : ℕ} (r : ℝ) (S : Finset (Fin n)) :
    (∑ σ : SignConfig n, independentLinkWeight r σ * ∏ i ∈ S, spin (σ i)) = r ^ S.card := by
  let f (i : Fin n) (c : Bool) := edgeStep r true c * (if i ∈ S then spin c else 1)
  have hf (i : Fin n) : (∑ c : Bool, f i c) = if i ∈ S then r else 1 := by
    by_cases hi : i ∈ S
    · simp only [f, hi, ite_true, edgeStep_mean]
    · simp only [f, hi, ite_false, mul_one, sum_edgeStep]
  calc
    _ = ∑ σ : SignConfig n, ∏ i, f i (σ i) := by
      simp only [independentLinkWeight, f, Finset.prod_mul_distrib]
      have hset : (Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S) = S := by simp
      simp only [← Finset.prod_filter, hset]
    _ = ∏ i, ∑ c : Bool, f i c := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [hf, ← Finset.prod_filter]
      simp

theorem independentLink_spin_mean {n : ℕ} (r : ℝ) (i : Fin (n + 1)) :
    (∑ σ : SignConfig n, independentLinkWeight r σ * spin (parityPath σ i)) = r ^ i.val := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  simp only [parityPath, spin_prefixParity_prefixLinks hi]
  rw [independentLink_product_mean, prefixLinks_card hi]

theorem independentLink_pair_mean {n : ℕ} (r : ℝ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    (∑ σ : SignConfig n, independentLinkWeight r σ *
      (spin (parityPath σ i) * spin (parityPath σ j))) = r ^ (j.val - i.val) := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  let A := prefixLinks n i.val
  let B := prefixLinks n j.val
  have hsub : A ⊆ B := by
    intro k hk
    simp only [A, B, prefixLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans_le hij
  have he (σ : SignConfig n) :
      spin (parityPath σ i) * spin (parityPath σ j) = ∏ k ∈ B \ A, spin (σ k) := by
    change spin (prefixParity σ i.val) * spin (prefixParity σ j.val) = _
    rw [spin_prefixParity_prefixLinks hi, spin_prefixParity_prefixLinks hj]
    change (∏ k ∈ A, spin (σ k)) * (∏ k ∈ B, spin (σ k)) = _
    rw [← Finset.prod_sdiff hsub (f := fun k => spin (σ k))]
    have hsq : (∏ k ∈ A, spin (σ k)) * (∏ k ∈ A, spin (σ k)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      simp only [← pow_two, spin_sq, Finset.prod_const_one]
    calc
      _ = ((∏ k ∈ A, spin (σ k)) * (∏ k ∈ A, spin (σ k))) *
            (∏ k ∈ B \ A, spin (σ k)) := by ring
      _ = _ := by rw [hsq, one_mul]
  simp_rw [he]
  rw [independentLink_product_mean, Finset.card_sdiff_of_subset hsub,
    prefixLinks_card hi, prefixLinks_card hj]

theorem independentLink_spin_covariance {n : ℕ} (r : ℝ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    (∑ σ : SignConfig n, independentLinkWeight r σ *
      ((spin (parityPath σ i) - r ^ i.val) * (spin (parityPath σ j) - r ^ j.val))) =
      r ^ (j.val - i.val) - r ^ i.val * r ^ j.val := by
  calc
    _ = (∑ σ : SignConfig n, independentLinkWeight r σ *
          (spin (parityPath σ i) * spin (parityPath σ j))) -
        r ^ j.val * (∑ σ : SignConfig n, independentLinkWeight r σ * spin (parityPath σ i)) -
        r ^ i.val * (∑ σ : SignConfig n, independentLinkWeight r σ * spin (parityPath σ j)) +
        (r ^ i.val * r ^ j.val) * (∑ σ : SignConfig n, independentLinkWeight r σ) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _ := by
      rw [independentLink_pair_mean r i j hij, independentLink_spin_mean r i,
        independentLink_spin_mean r j, independentLinkWeight_sum]
      ring

end

end PC003844

#print axioms PC003844.independentLink_product_mean
#print axioms PC003844.independentLink_pair_mean
#print axioms PC003844.independentLink_spin_covariance

/- Mean-spin deficits propagate through the two neighbors of each updated site. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private def stationarySpinMean {n : ℕ} (r : ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ y : SpinBridge n true, spinBridgeWeight r y * spin (y.val i)

private def circuitSpinMean {n : ℕ} (r : ℝ) (t : ℕ) (i : Fin (n + 1)) : ℝ :=
  ∑ y : SpinBridge n true, spinBridgeCircuit n true r t y (allPlusBridge n) * spin (y.val i)

def spinMeanDeficit {n : ℕ} (r : ℝ) (t : ℕ) (i : Fin (n + 1)) : ℝ :=
  circuitSpinMean r t i - stationarySpinMean r i

private theorem sum_circuit_apply {n : ℕ} (r : ℝ) (t : ℕ) (f : SpinBridge n true → ℝ) :
    (∑ y, spinBridgeCircuit n true r (t + 1) y (allPlusBridge n) * f y) =
      ∑ z, spinBridgeCircuit n true r t z (allPlusBridge n) * spinLayerApply r t f z := by
  simp only [spinBridgeCircuit_succ, Matrix.mul_apply, spinBridgeStep, spinLayerApply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem sum_weighted_neighbor {A : Type} [Fintype A]
    (w f g : A → ℝ) (a : ℝ) :
    (∑ y, w y * (a * (f y + g y))) = a * ((∑ y, w y * f y) + ∑ y, w y * g y) := by
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem stationarySpinMean_updated {n t : ℕ} {q : ℝ} (hq : 1 < q) (b : Bond n t) :
    stationarySpinMean (1 / q) b.val.succ = (1 / q) / (1 + (1 / q) ^ 2) *
      (stationarySpinMean (1 / q) b.val.castSucc + stationarySpinMean (1 / q) (rightSite b).succ) := by
  let r := 1 / q
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq
  calc
    _ = ∑ y : SpinBridge n true, spinBridgeWeight r y *
        spinLayerApply r t (fun z => spin (z.val b.val.succ)) y :=
      (spinLayerApply_preserves_average hq t _).symm
    _ = ∑ y : SpinBridge n true, spinBridgeWeight r y *
        (r / (1 + r ^ 2) * (spin (y.val b.val.castSucc) + spin (y.val (rightSite b).succ))) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [spinLayerApply_spin_updated hr y b]
    _ = _ := sum_weighted_neighbor _ _ _ _

theorem spinMeanDeficit_updated {n t : ℕ} {q : ℝ} (hq : 1 < q) (b : Bond n t) :
    spinMeanDeficit (1 / q) (t + 1) b.val.succ =
      (heatBathRate (1 / q) / 2) *
        (spinMeanDeficit (1 / q) t b.val.castSucc + spinMeanDeficit (1 / q) t (rightSite b).succ) := by
  let r := 1 / q
  let a := r / (1 + r ^ 2)
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq
  have hs' : stationarySpinMean r b.val.succ =
      a * (stationarySpinMean r b.val.castSucc + stationarySpinMean r (rightSite b).succ) :=
    stationarySpinMean_updated hq b
  have hc : circuitSpinMean r (t + 1) b.val.succ =
      a * (circuitSpinMean r t b.val.castSucc + circuitSpinMean r t (rightSite b).succ) := by
    calc
      _ = ∑ z : SpinBridge n true, spinBridgeCircuit n true r t z (allPlusBridge n) *
          spinLayerApply r t (fun y => spin (y.val b.val.succ)) z := sum_circuit_apply r t _
      _ = ∑ z : SpinBridge n true, spinBridgeCircuit n true r t z (allPlusBridge n) *
          (a * (spin (z.val b.val.castSucc) + spin (z.val (rightSite b).succ))) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [spinLayerApply_spin_updated hr z b]
      _ = _ := sum_weighted_neighbor _ _ _ _
  change spinMeanDeficit r (t + 1) b.val.succ = heatBathRate r / 2 * _
  unfold spinMeanDeficit
  have ha : heatBathRate r / 2 = a := by unfold heatBathRate a; ring
  rw [hc, hs', ha]
  ring

theorem spinMeanDeficit_fixed {n t : ℕ} {q : ℝ} (hq : 1 < q) (i : Fin (n + 1))
    (hi : ¬updatedVertex t i) : spinMeanDeficit (1 / q) (t + 1) i = spinMeanDeficit (1 / q) t i := by
  unfold spinMeanDeficit circuitSpinMean
  rw [sum_circuit_apply]
  simp only [spinLayerApply_spin_fixed (abs_inverse_lt_one_of_one_lt hq) _ i hi]

private theorem stationarySpinMean_le {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (i : Fin (n + 1)) : stationarySpinMean (1 / (q : ℝ)) i ≤ 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr := abs_inverse_lt_one_of_one_lt hq'
  unfold stationarySpinMean
  calc
    _ ≤ ∑ y : SpinBridge n true, spinBridgeWeight (1 / (q : ℝ)) y * 1 := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (by cases y.val i <;> norm_num [spin]) (spinBridgeWeight_pos hr hn y).le
    _ = 1 := by simp only [mul_one, spinBridgeWeight_sum hn hq]

private theorem stationarySpinMean_updated_le {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (i : Fin (n + 1)) (hi₀ : 0 < i.val) (hin : i.val < n) :
    stationarySpinMean (1 / (q : ℝ)) i ≤ heatBathRate (1 / (q : ℝ)) := by
  let r := 1 / (q : ℝ)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have ha : 0 ≤ r / (1 + r ^ 2) := by positivity
  obtain ⟨b, hb⟩ := (updatedVertex_iff (s := i.val - 1) i).mpr ⟨hi₀, hin, rfl⟩
  have h := stationarySpinMean_updated hq' b
  change stationarySpinMean r b.val.succ = r / (1 + r ^ 2) *
    (stationarySpinMean r b.val.castSucc + stationarySpinMean r (rightSite b).succ) at h
  change stationarySpinMean r i ≤ heatBathRate r
  rw [hb, h]
  calc
    _ ≤ r / (1 + r ^ 2) * (1 + 1) := mul_le_mul_of_nonneg_left
      (add_le_add (stationarySpinMean_le hn hq _) (stationarySpinMean_le hn hq _)) ha
    _ = _ := by unfold heatBathRate; ring

private theorem circuitSpinMean_zero {n : ℕ} (r : ℝ) (i : Fin (n + 1)) : circuitSpinMean r 0 i = 1 := by
  classical
  unfold circuitSpinMean
  rw [spinBridgeCircuit_zero, Finset.sum_eq_single (allPlusBridge n)]
  · simp [allPlusBridge, spin]
  · intro y _ hy
    simp [hy]
  · simp

theorem spinMeanDeficit_nonneg {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (t : ℕ) (i : Fin (n + 1)) :
    0 ≤ spinMeanDeficit (1 / (q : ℝ)) t i := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : 0 < 1 / (q : ℝ) := by positivity
  induction t generalizing i with
  | zero =>
    unfold spinMeanDeficit
    rw [circuitSpinMean_zero]
    exact sub_nonneg.mpr (stationarySpinMean_le hn hq i)
  | succ t ih =>
    by_cases hi : updatedVertex t i
    · obtain ⟨b, rfl⟩ := hi
      rw [spinMeanDeficit_updated hq' b]
      exact mul_nonneg (div_nonneg (heatBathRate_pos hr).le (by norm_num)) (add_nonneg (ih _) (ih _))
    · rw [spinMeanDeficit_fixed hq' i hi]
      exact ih i

theorem spinMeanDeficit_bulk {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (t : ℕ) (i : Fin (n + 1))
    (hi₀ : t < i.val) (hin : i.val + t < n) :
    (1 - heatBathRate (1 / (q : ℝ))) * heatBathRate (1 / (q : ℝ)) ^ t ≤
      spinMeanDeficit (1 / (q : ℝ)) t i := by
  let r := 1 / (q : ℝ)
  let γ := heatBathRate r
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : 0 < r := by positivity
  have hγ := heatBathRate_pos hr
  have hγ₁ := heatBathRate_lt_one ((le_abs_self r).trans_lt (abs_inverse_lt_one_of_one_lt hq'))
  change (1 - γ) * γ ^ t ≤ spinMeanDeficit r t i
  induction t generalizing i with
  | zero =>
    unfold spinMeanDeficit
    rw [circuitSpinMean_zero, pow_zero, mul_one]
    exact sub_le_sub_left (stationarySpinMean_updated_le hn hq i (by omega) (by omega)) 1
  | succ t ih =>
    by_cases hi : updatedVertex t i
    · obtain ⟨b, rfl⟩ := hi
      have hl := ih b.val.castSucc (by change t < b.val.val; change t + 1 < b.val.val + 1 at hi₀; omega)
        (by change b.val.val + t < n; change b.val.val + 1 + (t + 1) < n at hin; omega)
      have hr' := ih (rightSite b).succ
        (by change t < (b.val.val + 1) + 1; change t + 1 < b.val.val + 1 at hi₀; omega)
        (by change (b.val.val + 1) + 1 + t < n; change b.val.val + 1 + (t + 1) < n at hin; omega)
      rw [spinMeanDeficit_updated hq' b]
      calc
        _ = (γ / 2) * (((1 - γ) * γ ^ t) + ((1 - γ) * γ ^ t)) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hl hr') (div_nonneg hγ.le (by norm_num))
    · rw [spinMeanDeficit_fixed hq' i hi, pow_succ, ← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ.le _)) hγ₁.le).trans
        (ih i (by omega) (by omega))

theorem spinMeanDeficit_near_left {n q : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) (t : ℕ)
    (i : Fin (n + 1)) (hi : i.val = 1 ∨ i.val = 2) :
    (1 - heatBathRate (1 / (q : ℝ))) * (heatBathRate (1 / (q : ℝ)) / 2) ^ t ≤
      spinMeanDeficit (1 / (q : ℝ)) t i := by
  let r := 1 / (q : ℝ)
  let γ := heatBathRate r
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : 0 < r := by positivity
  have hγ := heatBathRate_pos hr
  have hγ₁ := heatBathRate_lt_one ((le_abs_self r).trans_lt (abs_inverse_lt_one_of_one_lt hq'))
  have ha : 0 ≤ γ / 2 := by positivity
  change (1 - γ) * (γ / 2) ^ t ≤ spinMeanDeficit r t i
  induction t generalizing i with
  | zero =>
    unfold spinMeanDeficit
    rw [circuitSpinMean_zero, pow_zero, mul_one]
    exact sub_le_sub_left (stationarySpinMean_updated_le (by omega) hq i (by omega) (by omega)) 1
  | succ t ih =>
    by_cases hu : updatedVertex t i
    · obtain ⟨b, rfl⟩ := hu
      change b.val.val + 1 = 1 ∨ b.val.val + 1 = 2 at hi
      rw [spinMeanDeficit_updated hq' b, pow_succ]
      change (1 - γ) * ((γ / 2) ^ t * (γ / 2)) ≤ (γ / 2) * _
      rw [← mul_assoc, mul_comm ((1 - γ) * (γ / 2) ^ t) (γ / 2)]
      apply mul_le_mul_of_nonneg_left _ ha
      rcases hi with hi | hi
      · have hb : (rightSite b).succ.val = 2 := by change b.val.val + 1 + 1 = 2; omega
        exact (ih _ (Or.inr hb)).trans
          (le_add_of_nonneg_left (spinMeanDeficit_nonneg (by omega) hq t _))
      · have hb : b.val.castSucc.val = 1 := by change b.val.val = 1; omega
        exact (ih _ (Or.inl hb)).trans
          (le_add_of_nonneg_right (spinMeanDeficit_nonneg (by omega) hq t _))
    · rw [spinMeanDeficit_fixed hq' i hu, pow_succ, ← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg ha _))
        (by linarith : γ / 2 ≤ 1)).trans (ih i hi)

end

end PC003844

#print axioms PC003844.spinMeanDeficit_bulk
#print axioms PC003844.spinMeanDeficit_near_left

/- Second moments of sums of spins centered at their unconditioned means. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

def centeredSpinSum {n : ℕ} (r : ℝ) (S : Finset (Fin (n + 1))) (x : SpinPath n) : ℝ :=
  ∑ i ∈ S, (spin (x i) - r ^ i.val)

private theorem independentLink_covariance_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (i j : Fin (n + 1)) :
    (∑ σ : SignConfig n, independentLinkWeight r σ *
      ((spin (parityPath σ i) - r ^ i.val) * (spin (parityPath σ j) - r ^ j.val))) ≤
      r ^ (j.val - i.val) + r ^ (i.val - j.val) - 1 := by
  rcases le_total i j with hij | hji
  · have hd : i.val - j.val = 0 := Nat.sub_eq_zero_of_le hij
    rw [independentLink_spin_covariance r i j hij, hd, pow_zero, add_sub_cancel_right]
    exact sub_le_self _ (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
  · have hd : j.val - i.val = 0 := Nat.sub_eq_zero_of_le hji
    calc
      _ = ∑ σ : SignConfig n, independentLinkWeight r σ *
          ((spin (parityPath σ j) - r ^ j.val) * (spin (parityPath σ i) - r ^ i.val)) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [mul_comm (spin (parityPath σ i) - r ^ i.val)]
      _ = _ := independentLink_spin_covariance r j i hji
      _ ≤ _ := by
        rw [hd, pow_zero, add_comm (1 : ℝ), add_sub_cancel_right]
        exact sub_le_self _ (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))

private theorem sum_powers_of_injective {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℕ)
    (hinj : Set.InjOn f ↑S) (hf : ∀ x ∈ S, f x ≤ n) :
    (∑ j ∈ S, r ^ f j) ≤ 1 / (1 - r) := by
  classical
  rw [← Finset.sum_image hinj]
  have hsub : S.image f ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf j hj))
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), r ^ k := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => pow_nonneg hr _)
    _ ≤ _ := by
      rw [Finset.range_eq_Ico]
      simpa only [pow_zero] using (geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hr hr₁)

private theorem sum_link_covariance_bound {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    (∑ j ∈ S, (r ^ (j.val - i.val) + r ^ (i.val - j.val) - 1)) ≤ 2 / (1 - r) := by
  classical
  let L := S.filter fun j => j ≤ i
  let R := S.filter fun j => ¬j ≤ i
  have hL (j : Fin (n + 1)) (hj : j ∈ L) : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
  have hR (j : Fin (n + 1)) (hj : j ∈ R) : i.val ≤ j.val := (lt_of_not_ge (Finset.mem_filter.mp hj).2).le
  have hl : Set.InjOn (fun j : Fin (n + 1) => i.val - j.val) ↑L := by
    intro j hj k hk he
    change i.val - j.val = i.val - k.val at he
    exact Fin.ext (by have h₁ := hL j hj; have h₂ := hL k hk; omega)
  have hr' : Set.InjOn (fun j : Fin (n + 1) => j.val - i.val) ↑R := by
    intro j hj k hk he
    change j.val - i.val = k.val - i.val at he
    exact Fin.ext (by have h₁ := hR j hj; have h₂ := hR k hk; omega)
  have hsplit : (∑ j ∈ L, (r ^ (j.val - i.val) + r ^ (i.val - j.val) - 1)) +
      (∑ j ∈ R, (r ^ (j.val - i.val) + r ^ (i.val - j.val) - 1)) = _ :=
    Finset.sum_filter_add_sum_filter_not S (· ≤ i) _
  rw [← hsplit]
  have hl' : (∑ j ∈ L, (r ^ (j.val - i.val) + r ^ (i.val - j.val) - 1)) = ∑ j ∈ L, r ^ (i.val - j.val) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.sub_eq_zero_of_le (hL j hj), pow_zero, add_comm, add_sub_cancel_right]
  have hr'' : (∑ j ∈ R, (r ^ (j.val - i.val) + r ^ (i.val - j.val) - 1)) = ∑ j ∈ R, r ^ (j.val - i.val) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.sub_eq_zero_of_le (hR j hj), pow_zero, add_sub_cancel_right]
  rw [hl', hr'']
  calc
    _ ≤ 1 / (1 - r) + 1 / (1 - r) := add_le_add
      (sum_powers_of_injective hr hr₁ L _ hl (by intro j _; have h := i.isLt; omega))
      (sum_powers_of_injective hr hr₁ R _ hr' (by intro j _; have h := j.isLt; omega))
    _ = _ := by ring

private theorem independentLink_centeredSpinSum_sq_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (S : Finset (Fin (n + 1))) :
    (∑ σ : SignConfig n, independentLinkWeight r σ * centeredSpinSum r S (parityPath σ) ^ 2) ≤
      (2 / (1 - r)) * (S.card : ℝ) := by
  let D (σ : SignConfig n) (i : Fin (n + 1)) := spin (parityPath σ i) - r ^ i.val
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ σ : SignConfig n, independentLinkWeight r σ * (D σ i * D σ j) := by
      change (∑ σ, independentLinkWeight r σ * (∑ i ∈ S, D σ i) ^ 2) = _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro σ _
      rw [mul_comm (D σ j) (D σ i)]
    _ ≤ ∑ _i ∈ S, 2 / (1 - r) := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.sum_le_sum fun j _ => independentLink_covariance_le hr i j).trans ?_
      exact sum_link_covariance_bound hr hr₁ S i
    _ = _ := by simp [mul_comm]

theorem plusBridge_centeredSpinSum_sq_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (S : Finset (Fin (n + 1))) :
    (∑ y : SpinBridge n true, spinBridgeWeight r y * centeredSpinSum r S y.val ^ 2) ≤
      (4 / (1 - r)) * (S.card : ℝ) := by
  let f (σ : SignConfig n) := centeredSpinSum r S (parityPath σ) ^ 2
  calc
    _ = ∑ y : SpinBridge n true, spinBridgeWeight r y *
        centeredSpinSum r S (parityPath (pathLinks y.val)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [parityPath_pathLinks y.val y.property.1]
    _ ≤ 2 * ∑ σ : SignConfig n, independentLinkWeight r σ * centeredSpinSum r S (parityPath σ) ^ 2 :=
      plusBridge_expectation_le_two_independent (n := n) hr f (fun σ => sq_nonneg _) hr₁
    _ ≤ 2 * ((2 / (1 - r)) * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (independentLink_centeredSpinSum_sq_le hr hr₁ S) (by norm_num)
    _ = _ := by ring

end

end PC003844

#print axioms PC003844.plusBridge_centeredSpinSum_sq_le

/- The odd-depth checkerboard sequence is a palindrome of self-adjoint projections. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private def bondsByParity {n s t : ℕ} (h : s % 2 = t % 2) : Bond n s ≃ Bond n t where
  toFun b := ⟨b.val, b.property.1, b.property.2.trans h⟩
  invFun b := ⟨b.val, b.property.1, b.property.2.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem spinLayerKernel_period {n s t : ℕ} (h : s % 2 = t % 2)
    (r : ℝ) (x y : SpinPath n) : spinLayerKernel r s x y = spinLayerKernel r t x y := by
  have he : sameExterior s x y ↔ sameExterior t x y := by
    simp only [sameExterior, updatedVertex_iff, h]
  by_cases hx : sameExterior s x y
  · unfold sameExterior at he hx
    rw [spinLayerKernel, spinLayerKernel, ite_eq_left hx, ite_eq_left (he.mp hx)]
    exact Fintype.prod_equiv (bondsByParity h) _ _ (fun b => rfl)
  · unfold sameExterior at he hx
    rw [spinLayerKernel, spinLayerKernel, ite_eq_right hx, ite_eq_right (mt he.mpr hx)]

private theorem spinLayerApply_period {n s t : ℕ} {η : Bool} (h : s % 2 = t % 2)
    (r : ℝ) (f : SpinBridge n η → ℝ) : spinLayerApply r s f = spinLayerApply r t f := by
  funext x
  simp only [spinLayerApply, spinLayerKernel_period h]

private def bridgeEvolve {n : ℕ} {η : Bool} (r : ℝ) (s : ℕ) :
    ℕ → (SpinBridge n η → ℝ) → (SpinBridge n η → ℝ)
  | 0, f => f
  | t + 1, f => spinLayerApply r (s + t) (bridgeEvolve r s t f)

private theorem bridgeEvolve_step_first {n : ℕ} {η : Bool} (r : ℝ) (s t : ℕ)
    (f : SpinBridge n η → ℝ) : bridgeEvolve r s (t + 1) f =
      bridgeEvolve r (s + 1) t (spinLayerApply r s f) := by
  induction t with
  | zero => simp [bridgeEvolve]
  | succ t ih =>
    change spinLayerApply r (s + (t + 1)) (bridgeEvolve r s (t + 1) f) =
      spinLayerApply r (s + 1 + t) (bridgeEvolve r (s + 1) t (spinLayerApply r s f))
    rw [ih, show s + (t + 1) = s + 1 + t by omega]

private def bridgePair {n : ℕ} {η : Bool} (r : ℝ) (f g : SpinBridge n η → ℝ) : ℝ :=
  ∑ x, spinBridgeWeight r x * f x * g x

private theorem bridgePair_odd_evolve {n : ℕ} {η : Bool} {q : ℝ} (hq : 1 < q) (s k : ℕ)
    (f : SpinBridge n η → ℝ) :
    bridgePair (1 / q) f (bridgeEvolve (1 / q) s (2 * k + 1) f) =
      bridgePair (1 / q) (bridgeEvolve (1 / q) s (k + 1) f) (bridgeEvolve (1 / q) s (k + 1) f) := by
  let r := 1 / q
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq
  have hq₀ : q ≠ 0 := by linarith
  change bridgePair r f (bridgeEvolve r s (2 * k + 1) f) = _
  induction k generalizing s f with
  | zero =>
    change bridgePair r f (spinLayerApply r s f) = bridgePair r (spinLayerApply r s f) (spinLayerApply r s f)
    have hp : spinLayerApply r s (spinLayerApply r s f) = spinLayerApply r s f :=
      funext (spinLayerApply_idempotent hr s f)
    calc
      _ = bridgePair r f (spinLayerApply r s (spinLayerApply r s f)) := by rw [hp]
      _ = _ := spinLayerApply_weighted_symm hq₀ s f _
  | succ k ih =>
    have hlen : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
    have hp : (s + (2 * k + 1 + 1)) % 2 = s % 2 := by omega
    rw [hlen]
    change bridgePair r f (spinLayerApply r (s + (2 * k + 1 + 1)) (bridgeEvolve r s (2 * k + 1 + 1) f)) = _
    rw [spinLayerApply_period hp, bridgeEvolve_step_first]
    calc
      _ = bridgePair r (spinLayerApply r s f) (bridgeEvolve r (s + 1) (2 * k + 1) (spinLayerApply r s f)) :=
        spinLayerApply_weighted_symm hq₀ s f _
      _ = bridgePair r (bridgeEvolve r (s + 1) (k + 1) (spinLayerApply r s f))
          (bridgeEvolve r (s + 1) (k + 1) (spinLayerApply r s f)) := ih (s + 1) _
      _ = _ := by rw [← bridgeEvolve_step_first]

private theorem bridgeEvolve_likelihood {n : ℕ} {η : Bool} {q : ℝ} (hn : 0 < n) (hq : 1 < q)
    (t : ℕ) (x : SpinBridge n η) : bridgeEvolve (1 / q) 0 t (bridgeLikelihood (1 / q) 0 x) =
      bridgeLikelihood (1 / q) t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [bridgeEvolve, Nat.zero_add, ih]
    exact funext fun y => (bridgeLikelihood_step hn hq t x y).symm

private theorem bridgePair_likelihood_zero {n : ℕ} {η : Bool} {r : ℝ} (hn : 0 < n) (hr : |r| < 1)
    (x : SpinBridge n η) (g : SpinBridge n η → ℝ) : bridgePair r (bridgeLikelihood r 0 x) g = g x := by
  unfold bridgePair
  rw [Finset.sum_eq_single x]
  · have hp := (spinBridgeWeight_pos hr hn x).ne'
    simp [bridgeLikelihood, spinBridgeCircuit_zero, hp]
  · intro y _ hy
    simp [bridgeLikelihood, spinBridgeCircuit_zero, hy]
  · simp

theorem bridgeLikelihood_odd_excess {n q : ℕ} {η : Bool} (hn : 0 < n) (hq : 2 ≤ q)
    (k : ℕ) (x : SpinBridge n η) :
    bridgeLikelihood (1 / (q : ℝ)) (2 * k + 1) x x - 1 =
      ∑ y, spinBridgeWeight (1 / (q : ℝ)) y * (bridgeLikelihood (1 / (q : ℝ)) (k + 1) x y - 1) ^ 2 := by
  let r := 1 / (q : ℝ)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq'
  have h := bridgePair_odd_evolve hq' 0 k (bridgeLikelihood r 0 x)
  rw [bridgeEvolve_likelihood hn hq', bridgeEvolve_likelihood hn hq', bridgePair_likelihood_zero hn hr] at h
  let f := bridgeLikelihood r (k + 1) x
  change bridgeLikelihood r (2 * k + 1) x x - 1 = _
  rw [h]
  calc
    bridgePair r f f - 1 = (∑ y, spinBridgeWeight r y * (f y * f y)) -
          2 * (∑ y, spinBridgeWeight r y * f y) + (∑ y : SpinBridge n η, spinBridgeWeight r y) := by
        rw [spinBridgeWeight_sum hn hq, bridgeLikelihood_normalization hn hr]
        unfold bridgePair
        simp only [mul_assoc]
        ring
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring

end

end PC003844

#print axioms PC003844.bridgeLikelihood_odd_excess

/- The odd-depth collision excess controls the squared mean-spin deficits. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private theorem centeredSpinSum_likelihood_pair {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (t : ℕ) (S : Finset (Fin (n + 1))) :
    (∑ y : SpinBridge n true, spinBridgeWeight (1 / (q : ℝ)) y *
        (bridgeLikelihood (1 / (q : ℝ)) t (allPlusBridge n) y - 1) *
          centeredSpinSum (1 / (q : ℝ)) S y.val) = ∑ i ∈ S, spinMeanDeficit (1 / (q : ℝ)) t i := by
  let r := 1 / (q : ℝ)
  let w (y : SpinBridge n true) := spinBridgeWeight r y
  let p (y : SpinBridge n true) := spinBridgeCircuit n true r t y (allPlusBridge n)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq'
  have hw : ∑ y, w y = 1 := spinBridgeWeight_sum hn hq
  have hp : ∑ y, p y = 1 := spinBridgeCircuit_stochastic hr t _
  have hweight (y : SpinBridge n true) : w y * (bridgeLikelihood r t (allPlusBridge n) y - 1) = p y - w y := by
    rw [mul_sub, mul_one]
    have hpos : w y ≠ 0 := (spinBridgeWeight_pos hr hn y).ne'
    change w y * (p y / w y) - w y = p y - w y
    field_simp
  change (∑ y, w y * (bridgeLikelihood r t (allPlusBridge n) y - 1) * centeredSpinSum r S y.val) = _
  simp only [hweight, centeredSpinSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (∑ y, p y * spin (y.val i)) - (∑ y, w y * spin (y.val i)) -
          ((∑ y, p y) - ∑ y, w y) * r ^ i.val := by
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      rw [hp, hw, sub_self, zero_mul, sub_zero]
      rfl

theorem odd_collision_controls_deficits {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (k : ℕ)
    (S : Finset (Fin (n + 1))) :
    (∑ i ∈ S, spinMeanDeficit (1 / (q : ℝ)) (k + 1) i) ^ 2 ≤
      (bridgeLikelihood (1 / (q : ℝ)) (2 * k + 1) (allPlusBridge n) (allPlusBridge n) - 1) *
        ((4 / (1 - 1 / (q : ℝ))) * (S.card : ℝ)) := by
  let r := 1 / (q : ℝ)
  let x := allPlusBridge n
  let w (y : SpinBridge n true) := spinBridgeWeight r y
  let f (y : SpinBridge n true) := bridgeLikelihood r (k + 1) x y - 1
  let H (y : SpinBridge n true) := centeredSpinSum r S y.val
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq'
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r < 1 := (le_abs_self r).trans_lt hr
  have hw (y : SpinBridge n true) : 0 ≤ w y := (spinBridgeWeight_pos hr hn y).le
  rw [← centeredSpinSum_likelihood_pair hn hq, bridgeLikelihood_odd_excess hn hq]
  change (∑ y, w y * f y * H y) ^ 2 ≤
    (∑ y, w y * f y ^ 2) * ((4 / (1 - r)) * (S.card : ℝ))
  calc
    _ ≤ (∑ y, w y * f y ^ 2) * (∑ y, w y * H y ^ 2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      · exact fun y _ => mul_nonneg (hw y) (sq_nonneg _)
      · exact fun y _ => mul_nonneg (hw y) (sq_nonneg _)
      · intro y _
        rw [show (w y * f y * H y) ^ 2 = w y * f y ^ 2 * (w y * H y ^ 2) by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (plusBridge_centeredSpinSum_sq_le hr₀ hr₁ S)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _))

end

end PC003844

#print axioms PC003844.odd_collision_controls_deficits

/- Attractiveness of the checkerboard updates and monotonicity at the all-plus path. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private theorem productExpectation_mono_weights {I : Type} [Fintype I] [DecidableEq I]
    (p q : I → Bool → ℝ) (F : (I → Bool) → ℝ) (hF : Monotone F)
    (hp : ∀ i c, 0 ≤ p i c) (hq : ∀ i c, 0 ≤ q i c)
    (hpn : ∀ i, ∑ c, p i c = 1) (hqn : ∀ i, ∑ c, q i c = 1)
    (hpq : ∀ i, p i true ≤ q i true) : productExpectation p F ≤ productExpectation q F := by
  let E (S : Finset I) := productExpectation (mixedWeights S q p) F
  have hstep (S : Finset I) (i : I) (hi : i ∉ S) : E S ≤ E (insert i S) := by
    let W := mixedWeights S q p
    have hw (j : I) (c : Bool) : 0 ≤ W j c := by
      unfold W mixedWeights
      split_ifs
      · exact hq j c
      · exact hp j c
    let G := coordinateConditionalSum W F i
    have hG : G false ≤ G true := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => hw j.val (v j))
      apply hF
      intro j
      by_cases hj : j = i
      · subst j
        rw [insertCoordinate_at, insertCoordinate_at]
        exact Bool.false_le true
      · rw [insertCoordinate_away _ _ _ _ hj, insertCoordinate_away _ _ _ _ hj]
    have h := mul_nonneg (sub_nonneg.mpr (hpq i)) (sub_nonneg.mpr hG)
    have hps := hpn i
    have hqs := hqn i
    rw [sum_two_spins] at hps hqs
    change productExpectation W F ≤ productExpectation (mixedWeights (insert i S) q p) F
    have h₁ : productExpectation W F = ∑ c, p i c * G c := by
      calc
        _ = productExpectation (Function.update W i (p i)) F :=
          congrArg (fun A => productExpectation A F) (mixedWeights_update_outside q p hi).symm
        _ = _ := productExpectation_update W F i (p i)
    have h₂ : productExpectation (mixedWeights (insert i S) q p) F = ∑ c, q i c * G c := by
      rw [mixedWeights_insert]
      exact productExpectation_update W F i (q i)
    rw [h₁, h₂, sum_two_spins, sum_two_spins]
    change p i false * G false + p i true * G true ≤ q i false * G false + q i true * G true
    rw [show p i false = 1 - p i true by linarith, show q i false = 1 - q i true by linarith]
    nlinarith
  have hS (S : Finset I) : E ∅ ≤ E S := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert i S hi ih => exact ih.trans (hstep S i hi)
  have hempty : mixedWeights (∅ : Finset I) q p = p := by funext j; simp [mixedWeights]
  have huniv : mixedWeights (Finset.univ : Finset I) q p = q := by funext j; simp [mixedWeights]
  simpa only [E, hempty, huniv] using hS Finset.univ

private theorem monotone_fillBridgeMidpoints {n s : ℕ} {η : Bool} (x y : SpinBridge n η)
    (v w : Bond n s → Bool) (hxy : x.val ≤ y.val) (hvw : v ≤ w) :
    (fillBridgeMidpoints s x v).val ≤ (fillBridgeMidpoints s y w).val := by
  intro j
  by_cases hj : updatedVertex s j
  · obtain ⟨b, rfl⟩ := hj
    simpa only [fillBridgeMidpoints, fillMidpoints_bond] using hvw b
  · simpa only [fillBridgeMidpoints, fillMidpoints_fixed _ _ _ hj] using hxy j

private theorem heatBath_true_mono {r : ℝ} (hr : |r| < 1) (hr₀ : 0 ≤ r)
    {a b c d : Bool} (hac : a ≤ c) (hbd : b ≤ d) : heatBath r a b true ≤ heatBath r c d true := by
  have hspin : Monotone spin := by
    intro x y hxy
    cases x <;> cases y <;> norm_num [spin]
    exact (show ¬(true ≤ false) by decide) hxy |>.elim
  have ha : 0 ≤ r / (2 * (1 + r ^ 2)) := div_nonneg hr₀ (mul_nonneg (by norm_num) (by positivity))
  simp only [heatBath_eq hr, show spin true = 1 from rfl, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hspin hac) (hspin hbd)) ha)

private theorem spinLayerApply_monotone {n : ℕ} {η : Bool} {r : ℝ} (hr : |r| < 1) (hr₀ : 0 ≤ r)
    (s : ℕ) (f : SpinBridge n η → ℝ) (hf : ∀ x y, x.val ≤ y.val → f x ≤ f y)
    (x y : SpinBridge n η) (hxy : x.val ≤ y.val) : spinLayerApply r s f x ≤ spinLayerApply r s f y := by
  rw [spinLayerApply_product, spinLayerApply_product]
  let p (z : SpinBridge n η) (b : Bond n s) (c : Bool) :=
    heatBath r (z.val b.val.castSucc) (z.val (rightSite b).succ) c
  let F (z : SpinBridge n η) (v : Bond n s → Bool) := f (fillBridgeMidpoints s z v)
  have hp (z : SpinBridge n η) (b : Bond n s) (c : Bool) : 0 ≤ p z b c := (heatBath_pos hr _ _ _).le
  have hn (z : SpinBridge n η) (b : Bond n s) : ∑ c, p z b c = 1 := heatBath_sum hr _ _
  change productExpectation (p x) (F x) ≤ productExpectation (p y) (F y)
  calc
    _ ≤ productExpectation (p x) (F y) := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (hf _ _ (monotone_fillBridgeMidpoints x y v v hxy le_rfl))
        (Finset.prod_nonneg fun b _ => hp x b (v b))
    _ ≤ _ := productExpectation_mono_weights _ _ _
      (fun v w h => hf _ _ (monotone_fillBridgeMidpoints y y v w le_rfl h))
      (hp x) (hp y) (hn x) (hn y)
      (fun b => heatBath_true_mono hr hr₀ (hxy b.val.castSucc) (hxy (rightSite b).succ))

private theorem allPlusBridge_max {n : ℕ} (x : SpinBridge n true) : x.val ≤ (allPlusBridge n).val := by
  intro j
  change x.val j ≤ true
  cases x.val j <;> decide

private theorem allPlusBridge_eq_of_le {n : ℕ} (x : SpinBridge n true)
    (h : (allPlusBridge n).val ≤ x.val) : x = allPlusBridge n :=
  Subtype.ext (le_antisymm (allPlusBridge_max x) h)

private theorem allPlusLikelihood_monotone {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (t : ℕ)
    (x y : SpinBridge n true) (hxy : x.val ≤ y.val) :
    bridgeLikelihood (1 / (q : ℝ)) t (allPlusBridge n) x ≤ bridgeLikelihood (1 / (q : ℝ)) t (allPlusBridge n) y := by
  let r := 1 / (q : ℝ)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq'
  have hr₀ : 0 ≤ r := by positivity
  induction t generalizing x y with
  | zero =>
    by_cases hx : x = allPlusBridge n
    · have hy := allPlusBridge_eq_of_le y (hx ▸ hxy)
      rw [hx, hy]
    · have hw := (spinBridgeWeight_pos hr hn y).le
      change bridgeLikelihood r 0 (allPlusBridge n) x ≤ bridgeLikelihood r 0 (allPlusBridge n) y
      simp only [bridgeLikelihood, spinBridgeCircuit_zero, Matrix.one_apply, hx, ite_false, zero_div]
      exact div_nonneg (by split_ifs <;> norm_num) hw
  | succ t ih =>
    rw [bridgeLikelihood_step hn hq', bridgeLikelihood_step hn hq']
    exact spinLayerApply_monotone hr hr₀ t _ ih x y hxy

theorem allPlusLikelihood_antitone {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) :
    Antitone (fun t => bridgeLikelihood (1 / (q : ℝ)) t (allPlusBridge n) (allPlusBridge n)) := by
  let r := 1 / (q : ℝ)
  let x := allPlusBridge n
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : |r| < 1 := abs_inverse_lt_one_of_one_lt hq'
  apply antitone_nat_of_succ_le
  intro t
  change bridgeLikelihood r (t + 1) x x ≤ bridgeLikelihood r t x x
  rw [bridgeLikelihood_step hn hq']
  calc
    _ ≤ ∑ y : SpinBridge n true, spinLayerKernel r t x.val y.val * bridgeLikelihood r t x x := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (allPlusLikelihood_monotone hn hq t y x (allPlusBridge_max y))
        (spinLayerKernel_nonneg hr _ _)
    _ = _ := by rw [← Finset.sum_mul, spinLayerKernel_sum hr, one_mul]

end

end PC003844

#print axioms PC003844.allPlusLikelihood_antitone

/- Collision lower bounds at short and long depths. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private theorem odd_excess_ge_of_uniform_deficit {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (k : ℕ)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ S, a ≤ spinMeanDeficit (1 / (q : ℝ)) (k + 1) i) :
    ((1 - 1 / (q : ℝ)) / 4) * (S.card : ℝ) * a ^ 2 ≤
      bridgeLikelihood (1 / (q : ℝ)) (2 * k + 1) (allPlusBridge n) (allPlusBridge n) - 1 := by
  let r := 1 / (q : ℝ)
  let C := 4 / (1 - r)
  let d := bridgeLikelihood r (2 * k + 1) (allPlusBridge n) (allPlusBridge n) - 1
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : r < 1 := (le_abs_self r).trans_lt (abs_inverse_lt_one_of_one_lt hq')
  have hC : 0 < C := by unfold C; positivity
  have hSc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hsum : (S.card : ℝ) * a ≤ ∑ i ∈ S, spinMeanDeficit r (k + 1) i := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h
  have hsq := pow_le_pow_left₀ (mul_nonneg hSc.le ha) hsum 2
  have hcs := hsq.trans (odd_collision_controls_deficits hn hq k S)
  change ((1 - r) / 4) * (S.card : ℝ) * a ^ 2 ≤ d
  have hpos : 0 < C * (S.card : ℝ) := mul_pos hC hSc
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    _ = ((S.card : ℝ) * a) ^ 2 := by
      unfold C
      field_simp [sub_ne_zero.mpr hr.ne']
    _ ≤ _ := hcs

private def collisionBulk {n k : ℕ} (_h : 4 * (2 * k + 1) ≤ n) : Finset (Fin (n + 1)) :=
  (Finset.univ : Finset (Fin (n - (2 * k + 3)))).map
    ⟨fun i => ⟨i.val + k + 2, by have hi := i.isLt; omega⟩, fun i j he => by
      apply Fin.ext
      have ht := congrArg Fin.val he
      change i.val + k + 2 = j.val + k + 2 at ht
      omega⟩

private theorem collisionBulk_card {n k : ℕ} (h : 4 * (2 * k + 1) ≤ n) :
    (collisionBulk h).card = n - (2 * k + 3) := by simp [collisionBulk]

private theorem collisionBulk_interior {n k : ℕ} (h : 4 * (2 * k + 1) ≤ n) (i : Fin (n + 1))
    (hi : i ∈ collisionBulk h) : k + 1 < i.val ∧ i.val + (k + 1) < n := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  have hj := j.isLt
  change k + 1 < j.val + k + 2 ∧ j.val + k + 2 + (k + 1) < n
  omega

private def collisionLowerConstant (q : ℕ) : ℝ :=
  (1 - 1 / (q : ℝ)) / 16 * (1 - heatBathRate (1 / (q : ℝ))) ^ 2

private theorem collisionLowerConstant_pos {q : ℕ} (hq : 2 ≤ q) : 0 < collisionLowerConstant q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr : 1 / (q : ℝ) < 1 := (le_abs_self _).trans_lt (abs_inverse_lt_one_of_one_lt hq')
  have hγ := heatBathRate_lt_one hr
  unfold collisionLowerConstant
  exact mul_pos (div_pos (sub_pos.mpr hr) (by norm_num)) (pow_pos (sub_pos.mpr hγ) _)

private theorem odd_collision_lower_short {n q k : ℕ} (hq : 2 ≤ q) (h : 4 * (2 * k + 1) ≤ n) :
    collisionLowerConstant q * (n : ℝ) * heatBathRate (1 / (q : ℝ)) ^ (2 * k + 2) ≤
      bridgeLikelihood (1 / (q : ℝ)) (2 * k + 1) (allPlusBridge n) (allPlusBridge n) - 1 := by
  let r := 1 / (q : ℝ)
  let γ := heatBathRate r
  let S := collisionBulk h
  have hn : 0 < n := by omega
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := (le_abs_self _).trans_lt (abs_inverse_lt_one_of_one_lt hq')
  have hγ := heatBathRate_pos hr₀
  have hγ₁ := heatBathRate_lt_one hr₁
  have hc : 4 * S.card ≥ n := by dsimp [S]; rw [collisionBulk_card h]; omega
  have hc' : (n : ℝ) / 4 ≤ (S.card : ℝ) := by
    have he : (n : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hc
    linarith
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := (1 - γ) * γ ^ (k + 1)
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ.le _)
  have hl : ((1 - r) / 4) * (S.card : ℝ) * a ^ 2 ≤ _ :=
    odd_excess_ge_of_uniform_deficit hn hq k S hS ha fun i hi =>
      let hi' := collisionBulk_interior h i hi
      spinMeanDeficit_bulk hn hq (k + 1) i hi'.1 hi'.2
  calc
    _ = ((1 - r) / 4) * ((n : ℝ) / 4) * a ^ 2 := by
      unfold collisionLowerConstant a
      change (1 - r) / 16 * (1 - γ) ^ 2 * (n : ℝ) * γ ^ (2 * k + 2) = _
      rw [show 2 * k + 2 = (k + 1) * 2 by omega, pow_mul]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc' (div_nonneg (sub_nonneg.mpr hr₁.le) (by norm_num))) (sq_nonneg a)).trans hl

private theorem odd_collision_lower_any {n q k : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) :
    collisionLowerConstant q * (heatBathRate (1 / (q : ℝ)) / 2) ^ (2 * k + 2) ≤
      bridgeLikelihood (1 / (q : ℝ)) (2 * k + 1) (allPlusBridge n) (allPlusBridge n) - 1 := by
  let r := 1 / (q : ℝ)
  let γ := heatBathRate r
  let i : Fin (n + 1) := ⟨1, by omega⟩
  let a := (1 - γ) * (γ / 2) ^ (k + 1)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := (le_abs_self _).trans_lt (abs_inverse_lt_one_of_one_lt hq')
  have hγ := heatBathRate_pos hr₀
  have hγ₁ := heatBathRate_lt_one hr₁
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg (div_nonneg hγ.le (by norm_num)) _)
  have hl := odd_excess_ge_of_uniform_deficit (by omega) hq k {i} ⟨i, by simp⟩ ha (by
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact spinMeanDeficit_near_left hn hq (k + 1) i (Or.inl rfl))
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hl
  calc
    _ = ((1 - r) / 16) * a ^ 2 := by
      unfold collisionLowerConstant a
      change (1 - r) / 16 * (1 - γ) ^ 2 * (γ / 2) ^ (2 * k + 2) = _
      rw [show 2 * k + 2 = (k + 1) * 2 by omega, pow_mul]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith : (1 - r) / 16 ≤ (1 - r) / 4) (sq_nonneg a)).trans hl

end

end PC003844

#print axioms PC003844.odd_collision_lower_short
#print axioms PC003844.odd_collision_lower_any

/- Convert the two collision lower bounds into a bound on the mixing scale. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private theorem succ_mul_pow_le_geom {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (t : ℕ) :
    ((t : ℝ) + 1) * u ^ t ≤ 1 / (1 - u) := by
  calc
    _ = ∑ _i ∈ Finset.range (t + 1), u ^ t := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range (t + 1), u ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_of_le_one hu hu₁.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := by
      rw [Finset.range_eq_Ico]
      simpa only [pow_zero] using (geom_sum_Ico_le_of_lt_one (m := 0) (n := t + 1) hu hu₁)

private theorem geometric_scale_from_collision {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < K ∧
      ∀ (n t : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        (4 * (2 * (t / 2) + 1) ≤ n → A * (n : ℝ) * γ ^ (2 * (t / 2) + 2) ≤ ε) →
        A * (γ / 2) ^ (2 * (t / 2) + 2) ≤ ε → (n : ℝ) * γ ^ t ≤ K * ε ^ θ := by
  let s := γ / 2
  have hs : 0 < s := by positivity
  have hsγ : s < γ := by dsimp [s]; linarith
  have hs₁ := hsγ.trans hγ₁
  have hlγ := Real.log_neg hγ hγ₁
  have hls := Real.log_neg hs hs₁
  have hlsγ := Real.log_lt_log hs hsγ
  let θ := (Real.log γ / Real.log s) / 2
  have hθ : 0 < θ := div_pos (div_pos_of_neg_of_neg hlγ hls) (by norm_num)
  have hθ₁ : θ ≤ 1 := by
    have h : Real.log γ / Real.log s < 1 := (div_lt_iff_of_neg hls).mpr
      (by simpa only [one_mul] using hlsγ)
    dsimp [θ]
    linarith
  let u := s ^ θ
  have hu : 0 < u := Real.rpow_pos_of_pos hs _
  have huγ : u * u = γ := by
    unfold u
    rw [← Real.rpow_add hs, Real.rpow_def_of_pos hs]
    have he : Real.log s * (θ + θ) = Real.log γ := by
      unfold θ
      field_simp [hls.ne]
      ring
    rw [he, Real.exp_log hγ]
  have hu₁ : u < 1 := by nlinarith [sq_nonneg (u - 1)]
  let M := (A * s ^ 2) ^ θ
  have hM : 0 < M := Real.rpow_pos_of_pos (mul_pos hA (pow_pos hs _)) _
  let K₀ := 1 / (A * γ ^ 2)
  let K₁ := (4 / (1 - u)) / M
  let K := K₀ + K₁
  have hK₀ : 0 < K₀ := by positivity
  have hK₁ : 0 < K₁ := div_pos (div_pos (by norm_num) (sub_pos.mpr hu₁)) hM
  refine ⟨θ, K, hθ, hθ₁, add_pos hK₀ hK₁, ?_⟩
  intro n t ε hε hε₁ hshort hlong
  have ht : 2 * (t / 2) + 2 ≤ t + 2 := by omega
  have hεθ : 0 < ε ^ θ := Real.rpow_pos_of_pos hε _
  by_cases h : 4 * (2 * (t / 2) + 1) ≤ n
  · have hl : (A * γ ^ 2) * ((n : ℝ) * γ ^ t) ≤ ε := by
      calc
        _ = A * (n : ℝ) * γ ^ (t + 2) := by rw [pow_add]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ.le hγ₁.le ht)
          (mul_nonneg hA.le (by positivity))).trans (hshort h)
    have hbound : (n : ℝ) * γ ^ t ≤ K₀ * ε := by
      unfold K₀
      rw [one_div, ← div_eq_inv_mul]
      exact (le_div_iff₀ (mul_pos hA (pow_pos hγ _))).mpr (by simpa only [mul_comm] using hl)
    have hεle : ε ≤ ε ^ θ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁.le hθ₁
    exact (hbound.trans (mul_le_mul_of_nonneg_left hεle hK₀.le)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₁.le) hεθ.le)
  · have hn : (n : ℝ) ≤ 4 * ((t : ℝ) + 1) := by
      exact_mod_cast (show n ≤ 4 * (t + 1) from by omega)
    have hl : (A * s ^ 2) * s ^ t ≤ ε := by
      calc
        _ = A * s ^ (t + 2) := by rw [pow_add]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs₁.le ht) hA.le).trans hlong
    have hpow := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hA.le (pow_nonneg hs.le 2)) (pow_nonneg hs.le t)) hl hθ.le
    rw [Real.mul_rpow (mul_nonneg hA.le (pow_nonneg hs.le 2)) (pow_nonneg hs.le t),
      ← Real.rpow_natCast_mul hs.le, mul_comm (t : ℝ) θ, Real.rpow_mul hs.le, Real.rpow_natCast] at hpow
    change M * u ^ t ≤ ε ^ θ at hpow
    have hpow' : u ^ t ≤ ε ^ θ / M := (le_div_iff₀ hM).mpr (by simpa only [mul_comm] using hpow)
    calc
      _ = ((n : ℝ) * u ^ t) * u ^ t := by rw [← huγ, mul_pow]; ring
      _ ≤ (4 / (1 - u)) * (ε ^ θ / M) := by
        apply mul_le_mul _ hpow' (pow_nonneg hu.le t) (by positivity)
        calc
          _ ≤ (4 * ((t : ℝ) + 1)) * u ^ t := mul_le_mul_of_nonneg_right hn (pow_nonneg hu.le _)
          _ = 4 * (((t : ℝ) + 1) * u ^ t) := by ring
          _ ≤ _ := by simpa only [mul_one_div] using
            mul_le_mul_of_nonneg_left (succ_mul_pow_le_geom hu.le hu₁ t) (by norm_num : (0 : ℝ) ≤ 4)
      _ = K₁ * ε ^ θ := by unfold K₁; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₀.le) hεθ.le

theorem exists_collision_controls_mixing_scale {q : ℕ} (hq : 2 ≤ q) :
    ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < K ∧
      ∀ (n t : ℕ) (ε : ℝ), 4 ≤ n → 0 < ε → ε < 1 →
        bridgeLikelihood (1 / (q : ℝ)) t (allPlusBridge n) (allPlusBridge n) - 1 ≤ ε →
        (n : ℝ) * heatBathRate (1 / (q : ℝ)) ^ t ≤ K * ε ^ θ := by
  let r := 1 / (q : ℝ)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := (le_abs_self r).trans_lt (abs_inverse_lt_one_of_one_lt hq')
  obtain ⟨θ, K, hθ, hθ₁, hK, hscale⟩ := geometric_scale_from_collision (collisionLowerConstant_pos hq)
    (heatBathRate_pos hr₀) (heatBathRate_lt_one hr₁)
  refine ⟨θ, K, hθ, hθ₁, hK, fun n t ε hn hε hε₁ h => ?_⟩
  have hl := sub_le_sub_right (allPlusLikelihood_antitone (by omega : 0 < n) hq
    (show t ≤ 2 * (t / 2) + 1 by omega)) 1
  exact hscale n t ε hε hε₁ (fun hs => (odd_collision_lower_short hq hs).trans (hl.trans h))
    ((odd_collision_lower_any hn hq).trans (hl.trans h))

end

end PC003844

#print axioms PC003844.exists_collision_controls_mixing_scale

/- The registered implication from anticoncentration to a relative two-design. -/
namespace PC003844

noncomputable section

open scoped BigOperators Classical

private theorem exp_sub_one_le_mul_of_le {z M : ℝ} (hz : 0 ≤ z) (h : z ≤ M) :
    Real.exp z - 1 ≤ Real.exp M * z := by
  have hl : 1 - Real.exp (-z) ≤ z := by linarith [Real.add_one_le_exp (-z)]
  calc
    _ = Real.exp z * (1 - Real.exp (-z)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ Real.exp z * z := mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hz

private theorem bridgeLikelihood_error_of_length_bound {n N t : ℕ} {η : Bool} {r : ℝ}
    (hn : 0 < n) (hnN : n ≤ N) (hr : 0 ≤ r) (hr₁ : r < 1) (x y : SpinBridge n η) :
    |bridgeLikelihood r t x y - 1| ≤ 1 / (((1 - r) / 2) ^ N) := by
  let a := (1 - r) / 2
  have ha₀ : 0 < a := div_pos (sub_pos.mpr hr₁) (by norm_num)
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  have haN := pow_pos ha₀ N
  have hr' : |r| < 1 := by rwa [abs_of_nonneg hr]
  have hy : a ^ N ≤ spinBridgeWeight r y :=
    (pow_le_pow_of_le_one ha₀.le ha₁ hnN).trans (spinBridgeWeight_lower_atom hr hr₁ hn y)
  have hpos (z : SpinBridge n η) := spinBridgeCircuit_nonneg hr' x z t
  have hprob : spinBridgeCircuit n η r t y x ≤ 1 := by
    rw [← spinBridgeCircuit_stochastic hr' t x]
    exact Finset.single_le_sum (fun z _ => hpos z) (Finset.mem_univ y)
  change |bridgeLikelihood r t x y - 1| ≤ 1 / a ^ N
  have hupper : bridgeLikelihood r t x y ≤ 1 / a ^ N := div_le_div₀ (by norm_num) hprob haN hy
  have hlower : 0 ≤ bridgeLikelihood r t x y := div_nonneg (hpos y) (spinBridgeWeight_pos hr' hn y).le
  have hone : 1 ≤ 1 / a ^ N := (le_div_iff₀ haN).mpr (by simpa using pow_le_one₀ ha₀.le ha₁)
  rw [abs_le]
  constructor <;> linarith

theorem anticoncentration_implies_relative_two_design :
    ∀ (q : ℕ) (hq : 2 ≤ q), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n t : ℕ), 2 ≤ n → Even n → ∀ ε : ℝ, 0 < ε → ε < 1 →
        collisionMoment n q t (by omega) ≤ (1 + ε) * haarCollision n q →
        ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ C * Real.rpow ε c ∧ IsRelativeTwoDesign n q t δ := by
  intro q hq
  let r := 1 / (q : ℝ)
  let γ := heatBathRate r
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr := abs_inverse_lt_one_of_one_lt hq'
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := (le_abs_self r).trans_lt hr
  have hγ := heatBathRate_pos hr₀
  obtain ⟨θ, K, hθ, _, hK, hscale⟩ := exists_collision_controls_mixing_scale hq
  obtain ⟨B, hB, hdecay⟩ := exists_bridgeLikelihood_uniform_decay hq (initialBridgeLogBound r)
    (initialBridgeLogBound_nonneg r)
  let N := ⌈K / γ⌉₊
  let D := 1 / (((1 - r) / 2) ^ N)
  have hD : 0 < D := one_div_pos.mpr (pow_pos (div_pos (sub_pos.mpr hr₁) (by norm_num)) _)
  let M := B * K
  have hM : 0 ≤ M := mul_nonneg hB hK.le
  let C := Real.exp M * M + D * (K / γ)
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le hM)
    (mul_pos hD (div_pos hK hγ))
  refine ⟨C, θ, hC, hθ, ?_⟩
  intro n t hn he ε hε hε₁ hcollision
  have hn₀ : 0 < n := by omega
  have ht := collisionMoment_pos_depth_of_small_excess hn hq hε hε₁ hcollision
  by_cases hn₂ : n = 2
  · subst n
    exact ⟨0, le_rfl, mul_nonneg hC.le (Real.rpow_nonneg hε.le _), isRelativeTwoDesign_two_site hq ht⟩
  have hn₄ : 4 ≤ n := by obtain ⟨k, hk⟩ := he; omega
  have hH : 0 < haarCollision n q := by
    have hq₀ : 0 < q := by omega
    unfold haarCollision
    positivity
  have hR := (div_le_iff₀ hH).mpr hcollision
  rw [registered_collision_ratio_eq_bridge hn₀ hq he ht] at hR
  change bridgeLikelihood r t (allPlusBridge n) (allPlusBridge n) ≤ 1 + ε at hR
  have hR' : bridgeLikelihood r t (allPlusBridge n) (allPlusBridge n) - 1 ≤ ε := by linarith only [hR]
  have hscale' : (n : ℝ) * γ ^ t ≤ K * ε ^ θ := hscale n t ε hn₄ hε hε₁ hR'
  have hε₀ : 0 ≤ ε ^ θ := Real.rpow_nonneg hε.le _
  have hεθ : ε ^ θ ≤ 1 := Real.rpow_le_one hε.le hε₁.le hθ.le
  refine ⟨C * ε ^ θ, mul_nonneg hC.le hε₀, le_rfl, isRelativeTwoDesign_of_bridgeLikelihood hn₀ he hq ht ?_⟩
  intro η x y
  by_cases ht₂ : 2 ≤ t
  · let z := B * (n : ℝ) * γ ^ t
    have hz : 0 ≤ z := mul_nonneg (mul_nonneg hB (by positivity)) (pow_nonneg hγ.le _)
    have hzε : z ≤ M * ε ^ θ := by
      simpa only [M, z, mul_assoc] using mul_le_mul_of_nonneg_left hscale' hB
    have hzM : z ≤ M := hzε.trans (mul_le_of_le_one_right hM hεθ)
    calc
      _ ≤ Real.exp z - 1 := hdecay hn₀ x (bridgeLikelihood_two_logBound hn₀ hr x) t ht₂ y
      _ ≤ Real.exp M * z := exp_sub_one_le_mul_of_le hz hzM
      _ ≤ Real.exp M * (M * ε ^ θ) := mul_le_mul_of_nonneg_left hzε (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hD.le (div_nonneg hK.le hγ.le))) hε₀
  · have ht₁ : t = 1 := by omega
    rw [ht₁, pow_one] at hscale'
    have hN : n ≤ N := by
      have hnγ : (n : ℝ) * γ ≤ K := hscale'.trans (mul_le_of_le_one_right hK.le hεθ)
      have hnK := (le_div_iff₀ hγ).mpr hnγ
      exact_mod_cast hnK.trans (Nat.le_ceil (K / γ))
    have hγK : γ ≤ K * ε ^ θ := by
      have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ hγ.le : γ ≤ (n : ℝ) * γ).trans hscale'
    have hδ : 1 ≤ (K / γ) * ε ^ θ := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hγ).mpr (by simpa only [one_mul] using hγK)
    calc
      _ ≤ D := bridgeLikelihood_error_of_length_bound hn₀ hN hr₀.le hr₁ x y
      _ ≤ D * ((K / γ) * ε ^ θ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ hD.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hM)) hε₀

end

end PC003844

#print axioms PC003844.anticoncentration_implies_relative_two_design
