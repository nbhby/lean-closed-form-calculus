module
public import ClosedForm.MassGraph
public import Mathlib.Analysis.Normed.Operator.Completeness

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ClosedForm
/-- Strictly positive resolvent parameter. -/
abbrev PositiveShift := Set.Ioi (0 : ℝ)
namespace MassFamily
open MassGraph
set_option maxHeartbeats 600000
variable {V H Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (a : Model V H Y) {q : ℝ} (hq : 0 < q)
include hq in
theorem twoShiftInverse (μ ν : PositiveShift) (h : H) :
    R a μ.property q ((h - (ν : ℝ) • R a ν.property q h) + (μ : ℝ) • R a ν.property q h)
      = R a ν.property q h :=
  (inverse a μ.property hq _ _).mp (full a ν.property hq h)

include hq in
theorem familyBound (μ : PositiveShift) (h : H) :
    ‖R a μ.property q h‖ ≤ (μ : ℝ)⁻¹ * ‖h‖ := by
  let y := R a μ.property q h
  have hh : 0 ≤ ⟪h - (μ : ℝ) • y, y⟫ := accretive a hq (full a μ.property hq h)
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hh
  have hi := real_inner_le_norm h y
  change ‖y‖ ≤ (μ : ℝ)⁻¹ * ‖h‖
  by_cases hzero : y = 0
  · simp [hzero, mul_nonneg (inv_nonneg.mpr μ.property.le) (norm_nonneg h)]
  · have hp : 0 < ‖y‖ := norm_pos_iff.mpr hzero
    have hz : (μ : ℝ) * ‖y‖ ≤ ‖h‖ := by
      apply (mul_le_mul_iff_left₀ hp).mp
      nlinarith only [hh, hi]
    calc ‖y‖ = (μ : ℝ)⁻¹ * ((μ : ℝ) * ‖y‖) := by rw [← mul_assoc, inv_mul_cancel₀ μ.property.ne', one_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr μ.property.le)


include hq in
theorem symmetry (μ : PositiveShift) (x y : H) :
    ⟪R a μ.property q x,y⟫ = ⟪x,R a μ.property q y⟫ := by
  have hh := symmetric a q (full a μ.property hq x) (full a μ.property hq y)
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at hh
  exact (sub_left_inj.mp hh).symm

def linear (hq : 0 < q) (μ : PositiveShift) : H →ₗ[ℝ] H where
  toFun := R a μ.property q
  map_add' x y := by
    apply ext_inner_right ℝ
    intro t
    rw [symmetry a hq,inner_add_left,inner_add_left,symmetry a hq,symmetry a hq]
  map_smul' c x := by
    apply ext_inner_right ℝ
    intro t
    rw [symmetry a hq,real_inner_smul_left,real_inner_smul_left,symmetry a hq,RingHom.id_apply]

def op (hq : 0 < q) (μ : PositiveShift) : H →L[ℝ] H :=
  (linear a hq μ).mkContinuous (μ : ℝ)⁻¹ (familyBound a hq μ)

theorem identity (μ ν : PositiveShift) :
    op a hq μ - op a hq ν = ((ν : ℝ) - (μ : ℝ)) • ((op a hq μ).comp (op a hq ν)) := by
  ext x
  let A := op a hq μ
  let B := op a hq ν
  have h : A (x - (ν : ℝ) • B x + (μ : ℝ) • B x) = B x := twoShiftInverse a hq μ ν x
  rw [map_add,map_sub,map_smul,map_smul] at h
  change A x - B x = ((ν : ℝ) - (μ : ℝ)) • A (B x)
  rw [sub_smul]
  calc
    _ = A x - (A x - (ν : ℝ) • A (B x) + (μ : ℝ) • A (B x)) := congrArg (A x - ·) h.symm
    _ = _ := by abel

variable [CompleteSpace H]

theorem dense (μ : PositiveShift) : DenseRange (op a hq μ) := by
  let T := (op a hq μ).toLinearMap
  change Dense (↑(LinearMap.range T) : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro f hf
  have ho := (Submodule.mem_orthogonal (LinearMap.range T) f).mp hf
  have hg : graph a q 0 f := by
    rw [MassGraph.adjoint a hq]
    intro s t ht
    have he : T (t + (μ : ℝ) • s) = s := (inverse a μ.property hq s t).mp ht
    rw [inner_zero_left,real_inner_comm]
    exact ho s ⟨_,he⟩
  have hz' : graph a q 0 0 := by
    rw [MassGraph.adjoint a hq]
    simp
  exact functional a hq hg hz'

end MassFamily
end ClosedForm
end
