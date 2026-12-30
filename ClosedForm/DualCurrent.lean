module
public import ClosedForm.AbelForm

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace ClosedForm.DualCurrent
open MassGraph MassFamily AbelForm
set_option maxHeartbeats 250000
variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (a : Model V X Y) {q z : ℝ} (hq : 0 < q) (hz : 0 < z)

def A (q z : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  K a q + z • (show X →L[ℝ] X →L[ℝ] ℝ from innerSL ℝ).bilinearComp a.M a.M
theorem A_eq (q z : ℝ) (u v : V) :
    A a q z u v = K a q u v + z * ⟪a.M u,a.M v⟫ := rfl
theorem sym (q z : ℝ) (u v : V) : A a q z u v = A a q z v u := by
  rw [A_eq,A_eq,K_sym a q u v,real_inner_comm (a.M u)]

include hq hz in
theorem nonneg (v : V) : 0 ≤ A a q z v v := by
  rw [A_eq,real_inner_self_eq_norm_sq]
  exact add_nonneg (K_pos a hq v) (mul_nonneg hz.le (sq_nonneg _))

/-- Same original shifted form, with any bounded linear source in the
original graph norm. This only changes the source, not the form/domain. -/
def withLoad (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) : GraphEnergy V Y :=
  { shift a hz (0:X) with load := ℓ }
theorem withLoad_eq (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) (q : ℝ) (u v : V) :
    (withLoad a hz ℓ).form q u v = A a q z u v := by
  change (shift a hz (0:X)).form q u v = A a q z u v
  rw [shifted,A_eq,K_eq]

def dual (q : ℝ) (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) := (withLoad a hz ℓ).solve q
include hq in
theorem dual_weak (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) (v : V) :
    A a q z (dual a q hz ℓ) v = ℓ v := by
  rw [← withLoad_eq a hz ℓ]
  exact (withLoad a hz ℓ).weak hq v

/-- Resolvent smoothing of the actual form-dual source into the mass Hilbert
space. No path-dependent event or assumed random variable is defined. -/
def reg (q : ℝ) (ℓ : V →L[ℝ] ℝ) (n : ℕ) : X :=
  (rate n : ℝ) • a.M (dual a q (rate_pos n) ℓ)

include hq in
theorem approx_shifted (u : V) (n : ℕ) (w : V) :
    A a q (rate n : ℝ) (approx a (q:=q) u n) w =
      (rate n : ℝ) * ⟪a.M u,a.M w⟫ := by
  have h := approx_weak a hq u n w
  rw [A_eq]
  rw [inner_sub_left] at h
  linarith only [h]

include hq in
theorem reg_pair (ℓ : V →L[ℝ] ℝ) (v : V) (n : ℕ) :
    ⟪reg a q ℓ n,a.M v⟫ = ℓ (approx a (q:=q) v n) := by
  let w := dual a q (rate_pos n) ℓ
  have h := dual_weak a hq (rate_pos n) ℓ (approx a (q:=q) v n)
  change A a q (rate n : ℝ) w (approx a (q:=q) v n) = _ at h
  rw [sym a q _ w _,approx_shifted a hq] at h
  change ⟪(rate n : ℝ) • a.M w,a.M v⟫ = _
  rw [real_inner_smul_left,real_inner_comm (a.M v)]
  exact h

include hq in
theorem reg_pair_limit (hinj : Function.Injective a.M) (ℓ : V →L[ℝ] ℝ) (v : V) :
    Tendsto (fun n => ⟪reg a q ℓ n,a.M v⟫) atTop (𝓝 (ℓ v)) := by
  apply ((ℓ.continuous.tendsto v).comp (approx_limit a hq hinj v)).congr
  intro n
  exact (reg_pair a hq ℓ v n).symm

include hq in
theorem mass_bound (u : V) (n : ℕ) : ‖a.M (approx a (q:=q) u n)‖ ≤ ‖a.M u‖ := by
  have hm : a.M (approx a (q:=q) u n) =
      (rate n : ℝ) • MassFamily.op a hq (rate n) (a.M u) := by
    change MassFamily.op a hq (rate n) ((rate n : ℝ) • a.M u) = _
    rw [map_smul]
  rw [hm,norm_smul,Real.norm_eq_abs,abs_of_pos (rate_pos n)]
  have h := familyBound a hq (rate n) (a.M u)
  change ‖MassFamily.op a hq (rate n) (a.M u)‖ ≤ _ at h
  refine (mul_le_mul_of_nonneg_left h (rate_pos n).le).trans ?_
  rw [← mul_assoc,mul_inv_cancel₀ (rate_pos n).ne',one_mul]

include hq hz in
theorem energy_bound (u : V) (n : ℕ) :
    A a q z (approx a (q:=q) u n) (approx a (q:=q) u n) ≤ A a q z u u := by
  let v := approx a (q:=q) u n
  have h := best_bound a hq u n
  change K a q v v + (rate n : ℝ)*‖a.M v-a.M u‖^2 ≤ K a q u u at h
  have hK : K a q v v ≤ K a q u u :=
    (le_add_of_nonneg_right (mul_nonneg (rate_pos n).le (sq_nonneg _))).trans h
  have hM : ‖a.M v‖ ≤ ‖a.M u‖ := mass_bound a hq u n
  change A a q z v v ≤ _
  rw [A_eq,A_eq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact add_le_add hK (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM _) hz.le)

include hq hz in
theorem variational (w v : V) : 2 * A a q z w v - A a q z v v ≤ A a q z w w := by
  have h := nonneg a hq hz (w-v)
  simp only [map_sub] at h
  change 0 ≤ (A a q z w w-A a q z v w)-(A a q z w v-A a q z v v) at h
  rw [sym a q z v w] at h
  linarith only [h]

def back (q : ℝ) (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) (n : ℕ) : V :=
  (shift a hz (reg a q ℓ n)).solve q
include hq in
theorem back_weak (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) (n : ℕ) (v : V) :
    A a q z (back a q hz ℓ n) v = ⟪reg a q ℓ n,a.M v⟫ := by
  have h := (shift a hz (reg a q ℓ n)).weak hq v
  rw [shifted] at h
  rw [A_eq,K_eq]
  exact h

def energy (q : ℝ) (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) :=
  A a q z (dual a q hz ℓ) (dual a q hz ℓ)
def regEnergy (q : ℝ) (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) (n : ℕ) :=
  ⟪reg a q ℓ n,MassGraph.R a hz q (reg a q ℓ n)⟫
include hq in
theorem regEnergy_eq (hz : 0 < z) (ℓ : V →L[ℝ] ℝ) (n : ℕ) :
    regEnergy a q hz ℓ n = A a q z (back a q hz ℓ n) (back a q hz ℓ n) :=
  (back_weak a hq hz ℓ n _).symm

include hq hz in
theorem energy_upper (ℓ : V →L[ℝ] ℝ) (n : ℕ) :
    regEnergy a q hz ℓ n ≤ energy a q hz ℓ := by
  let w := dual a q hz ℓ
  let v := back a q hz ℓ n
  have h := variational a hq hz w (approx a (q:=q) v n)
  have h₁ := dual_weak a hq hz ℓ (approx a (q:=q) v n)
  change A a q z w _ = _ at h₁
  rw [h₁,← reg_pair a hq ℓ v n,← back_weak a hq hz ℓ n v] at h
  have h₂ := energy_bound a hq hz v n
  rw [regEnergy_eq a hq]
  change A a q z v v ≤ A a q z w w
  linarith only [h,h₂]

include hq hz in
theorem energy_lower (ℓ : V →L[ℝ] ℝ) (n : ℕ) :
    2*⟪reg a q ℓ n,a.M (dual a q hz ℓ)⟫ - energy a q hz ℓ ≤ regEnergy a q hz ℓ n := by
  have h := variational a hq hz (back a q hz ℓ n) (dual a q hz ℓ)
  rw [back_weak a hq hz ℓ n (dual a q hz ℓ)] at h
  rw [regEnergy_eq a hq]
  exact h

include hq hz in
/-- A uniform finite-energy bound and exact discounted resolvent limit for
the source regularizations. An analytic dual energy, not the variance of
an assumed process. -/
theorem energy_limit (hinj : Function.Injective a.M) (ℓ : V →L[ℝ] ℝ) :
    Tendsto (regEnergy a q hz ℓ) atTop (𝓝 (energy a q hz ℓ)) := by
  have he := reg_pair_limit a hq hinj ℓ (dual a q hz ℓ)
  rw [← dual_weak a hq hz ℓ (dual a q hz ℓ)] at he
  change Tendsto _ _ (𝓝 (energy a q hz ℓ)) at he
  have h := (he.const_mul 2).sub_const (energy a q hz ℓ)
  rw [show 2*energy a q hz ℓ-energy a q hz ℓ=energy a q hz ℓ by ring] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (energy_lower a hq hz ℓ) (energy_upper a hq hz ℓ)

end ClosedForm.DualCurrent
end
