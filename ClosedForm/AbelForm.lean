module
public import ClosedForm.MassFamily
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace ClosedForm.AbelForm
open MassGraph MassFamily
set_option maxHeartbeats 250000
variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (a : Model V X Y) {q : ℝ} (hq : 0 < q)

/-- The closed form, without the mass contribution, as a genuine continuous
bilinear functional in the original graph norm. -/
def K (q : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  a.p.form q - (show X →L[ℝ] X →L[ℝ] ℝ from innerSL ℝ).bilinearComp a.M a.M
theorem K_eq (q : ℝ) (v w : V) : K a q v w = kinetic a q v w := rfl
theorem K_sym (q : ℝ) (v w : V) : K a q v w = K a q w v := by
  rw [K_eq,K_eq,kinetic,kinetic,GraphEnergy.form_eq,GraphEnergy.form_eq,a.p.sym,
    real_inner_comm (a.M v),real_inner_comm (a.p.J v)]
include hq in
theorem K_pos (v : V) : 0 ≤ K a q v v := positive a hq v

def rate (n : ℕ) : PositiveShift := ⟨(n:ℝ)+1,by change 0 < (n:ℝ)+1; positivity⟩
theorem rate_one (n : ℕ) : 1 ≤ (rate n : ℝ) := by change 1 ≤ (n:ℝ)+1; linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem rate_mono : Monotone (fun n => (rate n : ℝ)) := by
  intro n m h
  change (n:ℝ)+1 ≤ (m:ℝ)+1
  gcongr

/-- The Yosida approximation lifted back into the actual form domain, via its
unique variational solution rather than a new approximation domain. -/
theorem rate_pos (n : ℕ) : 0 < (rate n : ℝ) := lt_of_lt_of_le zero_lt_one (rate_one n)

def approx (u : V) (n : ℕ) : V :=
  (shift a (rate_pos n) ((rate n : ℝ) • a.M u)).solve q

def cost (u : V) (n : ℕ) (v : V) :=
  K a q v v + (rate n : ℝ)*‖a.M v - a.M u‖^2

include hq in
theorem approx_weak (u : V) (n : ℕ) (w : V) :
    K a q (approx a (q:=q) u n) w +
      (rate n : ℝ) * ⟪a.M (approx a (q:=q) u n) - a.M u,a.M w⟫ = 0 := by
  let z := rate n
  have h := (shift a (rate_pos n) ((z:ℝ) • a.M u)).weak hq w
  rw [shifted] at h
  change kinetic a q (approx a (q:=q) u n) w + (z:ℝ)*⟪a.M (approx a (q:=q) u n),a.M w⟫ = ⟪(z:ℝ) • a.M u,a.M w⟫ at h
  rw [real_inner_smul_left] at h
  rw [K_eq,inner_sub_left]
  linarith only [h]

include hq in
theorem loss_gap (u : V) (n : ℕ) (v : V) :
    cost a (q:=q) u n v - cost a (q:=q) u n (approx a (q:=q) u n) =
      K a q (v-approx a (q:=q) u n) (v-approx a (q:=q) u n) +
      (rate n : ℝ)*‖a.M (v-approx a (q:=q) u n)‖^2 := by
  let w := approx a (q:=q) u n
  have hw := approx_weak a hq u n (v-w)
  change K a q w (v-w) + (rate n : ℝ) * ⟪a.M w-a.M u,a.M (v-w)⟫ = 0 at hw
  change K a q v v + (rate n : ℝ)*‖a.M v - a.M u‖^2 -
    (K a q w w + (rate n : ℝ)*‖a.M w - a.M u‖^2) = K a q (v-w) (v-w) + (rate n : ℝ)*‖a.M (v-w)‖^2
  simp only [← real_inner_self_eq_norm_sq,map_sub,inner_sub_left,inner_sub_right] at hw ⊢
  change _ = (K a q v v-K a q w v)-(K a q v w-K a q w w)+_
  rw [K_sym a q v w,real_inner_comm (a.M v) (a.M w),
    real_inner_comm (a.M u) (a.M v),real_inner_comm (a.M u) (a.M w)] 
  rw [real_inner_comm (a.M v) (a.M w)] at hw
  nlinarith only [hw]

include hq in
theorem minimizes (u : V) (n : ℕ) (v : V) :
    cost a (q:=q) u n (approx a (q:=q) u n) ≤ cost a (q:=q) u n v := by
  have h := loss_gap a hq u n v
  have h' := K_pos a hq (v-approx a (q:=q) u n)
  have hz := (rate_pos n)
  exact sub_nonneg.mp (h.trans_ge (add_nonneg h' (by positivity)))

def best (u : V) (n : ℕ) := cost a (q:=q) u n (approx a (q:=q) u n)
include hq in
theorem best_mono (u : V) : Monotone (best a (q:=q) u) := by
  intro n m hnm
  let v := approx a (q:=q) u m
  have h := minimizes a hq u n v
  change _ ≤ cost a (q:=q) u m v
  exact h.trans (by unfold cost; gcongr; exact rate_mono hnm)
include hq in
theorem best_bound (u : V) (n : ℕ) : best a (q:=q) u n ≤ K a q u u := by
  have h := minimizes a hq u n u
  simpa only [best,cost,sub_self,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] using h

include hq in
/-- High-shift variational minimizers are Cauchy in the true form domain.
The minimized penalized costs increase while staying below K(u,u). -/

theorem gap_bound (u : V) (n m : ℕ) (hnm : n ≤ m) :
    a.p.form q (approx a (q:=q) u m-approx a (q:=q) u n)
      (approx a (q:=q) u m-approx a (q:=q) u n) ≤
      best a (q:=q) u m - best a (q:=q) u n := by
  let v := approx a (q:=q) u m
  let w := approx a (q:=q) u n
  calc
    _ = K a q (v-w) (v-w) + ‖a.M (v-w)‖^2 := by
      rw [K_eq,kinetic,real_inner_self_eq_norm_sq,sub_add_cancel]
    _ ≤ K a q (v-w) (v-w)+(rate n : ℝ)*‖a.M (v-w)‖^2 := by
      apply add_le_add_right
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (rate_one n) (sq_nonneg ‖a.M (v-w)‖)
    _ = cost a (q:=q) u n v - cost a (q:=q) u n w := (loss_gap a hq _ _ _).symm
    _ ≤ _ := by
      unfold best
      apply sub_le_sub_right
      unfold cost
      gcongr
      exact rate_mono hnm

include hq in
theorem approx_limit (hinj : Function.Injective a.M) (u : V) :
    Tendsto (approx a (q:=q) u) atTop (𝓝 u) := by
  let b := best a (q:=q) u
  let v := approx a (q:=q) u
  have hb : Tendsto b atTop (𝓝 (⨆ n, b n)) :=
    tendsto_atTop_ciSup (best_mono a hq u) ⟨K a q u u,forall_mem_range.mpr (best_bound a hq u)⟩
  have hbc := hb.cauchySeq
  obtain ⟨c,hc,hbound⟩ := a.p.coercive hq
  have hbd (n m : ℕ) (hmn : n ≤ m) : c*‖v m-v n‖^2 ≤ b m-b n := by
    have h := hbound (v m-v n)
    rw [mul_assoc,← sq] at h
    exact h.trans (gap_bound a hq u n m hmn)
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hbc ⊢
    intro ε hε
    obtain ⟨N,hN⟩ := hbc (c*ε^2) (by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    have hsmall : |b m-b n| < c*ε^2 := by simpa only [Real.dist_eq] using hN m hm n hn
    have hgap : c*‖v n-v m‖^2 ≤ |b m-b n| := by
      rcases le_total n m with h|h
      · rw [norm_sub_rev]
        exact (hbd n m h).trans (le_abs_self _)
      · rw [abs_sub_comm]
        exact (hbd m n h).trans (le_abs_self _)
    rw [dist_eq_norm]
    by_contra! he
    exact (not_lt.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hε.le he 2) hc.le)) (hgap.trans_lt hsmall)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hmass (n : ℕ) : ‖a.M (v n)-a.M u‖^2 ≤ K a q u u / (rate n : ℝ) := by
    rw [le_div_iff₀ (rate_pos n),mul_comm]
    have h := best_bound a hq u n
    change K a q (v n) (v n) + (rate n : ℝ)*‖a.M (v n)-a.M u‖^2 ≤ _ at h
    linarith only [h,K_pos a hq (v n)]
  have hz : Tendsto (fun n : ℕ => (rate n : ℝ)) atTop atTop := by
    change Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop
    apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    · intro n; linarith
    · exact tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => K a q u u / (rate n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hz).const_mul (K a q u u)
  have hzero : Tendsto (fun n => ‖a.M (v n)-a.M u‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => sq_nonneg _) hmass
  have hw' := (((a.M.continuous.tendsto w).comp hw).sub_const (a.M u)).norm.pow 2
  have hh : ‖a.M w-a.M u‖^2 = 0 := tendsto_nhds_unique hw' hzero
  have he : w = u := hinj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh)))
  rwa [he] at hw

include hq in
/-- Abel high-shift form identity: on the original form domain, the
infinitesimal bilinear form is recovered from the original resolvent. -/
theorem abel (hinj : Function.Injective a.M) (u w : V) :
    Tendsto (fun n => (rate n : ℝ)*⟪a.M u-(rate n : ℝ) • MassFamily.op a hq (rate n) (a.M u), a.M w⟫)
      atTop (𝓝 (kinetic a q u w)) := by
  have h := approx_limit a hq hinj u
  have hc : Continuous (fun v => K a q v w) :=
    (K a q).continuous.clm_apply continuous_const
  have hlim := (hc.tendsto u).comp h
  rw [K_eq] at hlim
  apply hlim.congr
  intro n
  have hm : a.M (approx a (q:=q) u n) =
      (rate n : ℝ) • MassFamily.op a hq (rate n) (a.M u) := by
    change MassFamily.op a hq (rate n) ((rate n : ℝ) • a.M u) = _
    rw [map_smul]
  have he := approx_weak a hq u n w
  change K a q (approx a (q:=q) u n) w = _
  rw [← hm,inner_sub_left]
  rw [inner_sub_left] at he
  linarith only [he]

end ClosedForm.AbelForm
end
