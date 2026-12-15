module

public import P.WittTransformOfLinearIndependent_M01480
import P.DerivationFrameBaseChange_M07698
import P.SubmoduleLimitModel_M81099

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

structure PolynomialSLRepresentation (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  representation_eq_sum_smul : ∀ α, (ρ (special_linear_element α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  unipotent_expansion : ∀ β, (ρ (elementary_sl_matrix β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  torus_weight_expansion : ∀ t : Kˣ, (ρ (diagonal_unit t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def local_vojta_condition (s : OnePoint K) (r : RatFunc K) : Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def place_subalgebra_1 (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, local_vojta_condition s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def specializes_to (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem local_vojta_iff_mem_frame {s : OnePoint K} {r : RatFunc K} : local_vojta_condition s r ↔ r ∈ ValuedPolynomials_1.derivation_frame_base_change s := ValuedPolynomials_1.mem_regular_locus_iff.symm
private theorem tensor_mem_place_subalgebra {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ ValuedPolynomials_1.derivation_frame_base_change s)
    (hx : x ∈ S) : r ⊗ₜ x ∈ place_subalgebra_1 s S := Submodule.subset_span ⟨r, x, local_vojta_iff_mem_frame.2 hr, hx, rfl⟩
private theorem dual_evaluation_mem_derivation_frame {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W) {w : RatFunc K ⊗[K] W}
    (hw : w ∈ place_subalgebra_1 s S) : ValuedPolynomials_1.weight_bound_of_log_separation (RatFunc K) f w ∈ ValuedPolynomials_1.derivation_frame_base_change s := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, x, hr, -, rfl⟩ := hw
    rw [ValuedPolynomials_1.dual_evaluation_tmul]
    exact ValuedPolynomials_1.derivation_frame_smul _ (local_vojta_iff_mem_frame.1 hr)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower]; exact ValuedPolynomials_1.derivation_frame_smul _ ha
theorem specializes_to.plane_interpolation_bound {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : specializes_to c w x) (h' : specializes_to c w x') :
    x = x' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e' := congrArg (ValuedPolynomials_1.weight_bound_of_log_separation (RatFunc K) f) e
  simp only [map_add, map_smul, ValuedPolynomials_1.dual_evaluation_tmul, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e'
  refine ValuedPolynomials_1.constant_eq_zero_of_local_divisibility (c := c) (sub_mem (dual_evaluation_mem_derivation_frame f hu') (dual_evaluation_mem_derivation_frame f hu)) ?_
  rw [map_sub, map_sub]
  linear_combination e'
def PolynomialSLRepresentation.UniformTestBounds {n : ℕ} (R : PolynomialSLRepresentation K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem smul_base_change_mem_place_subalgebra {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ ValuedPolynomials_1.derivation_frame_base_change s)
    {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ place_subalgebra_1 s S) :
    r • T.baseChange (RatFunc K) w ∈ place_subalgebra_1 s S := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r', x, hr', hx, rfl⟩ := hw
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact tensor_mem_place_subalgebra (mul_mem hr (local_vojta_iff_mem_frame.1 hr')) (hT x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ _ ha
private theorem pla_100 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ ValuedPolynomials_1.derivation_frame_base_change s) (N : ℕ)
    {T : ℕ → Module.End K W} (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ place_subalgebra_1 s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ place_subalgebra_1 s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => smul_base_change_mem_place_subalgebra (pow_mem hr l) (hT l) hw
private theorem specializes_to.exists_bounded_local_ideal_expansion (c : K) : specializes_to c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
private theorem specializes_to.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : specializes_to c w x) (h' : specializes_to c w' x') :
    specializes_to c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
private theorem specializes_to.specializes_to_smul_base_change {c : K} (r : ValuedPolynomials_1.derivation_frame_base_change (c : OnePoint K)) (T : Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : specializes_to c w x) :
    specializes_to c (r.1 • T.baseChange (RatFunc K) w) (ValuedPolynomials_1.ev c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', e⟩ := ValuedPolynomials_1.constant_coeff_of_separable r
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) u,
    add_mem (tensor_mem_place_subalgebra hr' trivial) (smul_base_change_mem_place_subalgebra r.2 (fun _ _ => Submodule.mem_top) hu), ?_⟩
  have e' : r.1 • ((1 : RatFunc K) ⊗ₜ[K] T x) = 1 ⊗ₜ (ValuedPolynomials_1.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, e', smul_comm r.1, add_assoc]
private theorem specializes_to.specializes_to_endomorphism_polynomial {c : K} (r : ValuedPolynomials_1.derivation_frame_base_change (c : OnePoint K)) (N : ℕ) (T : ℕ → Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : specializes_to c w x) :
    specializes_to c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, ValuedPolynomials_1.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using specializes_to.exists_bounded_local_ideal_expansion c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    have := h.specializes_to_smul_base_change (r ^ N) (T N)
    rw [map_pow] at this
    exact ih.add this
private theorem special_linear_induction_local {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (special_linear_element a)) (hu : ∀ a, p (elementary_sl_matrix a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h₀ : special_linear_element (0 : A) = 1 := by simpa using ValuedPolynomials_1.special_linear_element_add (0 : A) 0
  have h₀' : elementary_sl_matrix (0 : A) = 1 := by simpa using ValuedPolynomials_1.elementary_matrix_add (0 : A) 0
  have hg : g ∈ Subgroup.closure (Set.range (special_linear_element (A := A)) ∪ Set.range elementary_sl_matrix) := by
    rw [special_linear_generators_closure]; trivial
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx; exacts [hl a, hu a]
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx
    · rw [inv_eq_of_mul_eq_one_right (b := special_linear_element (-a)) (by rw [← ValuedPolynomials_1.special_linear_element_add, add_neg_cancel, h₀])]
      exact hl _
    · rw [inv_eq_of_mul_eq_one_right (b := elementary_sl_matrix (-a)) (by rw [← ValuedPolynomials_1.elementary_matrix_add, add_neg_cancel, h₀'])]
      exact hu _
  | one => exact h₀ ▸ hl 0
  | mul x y _ _ hx hy => exact hm x y hx hy
private theorem exists_common_number_field {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, local_vojta_condition s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (ValuedPolynomials_1.derivation_frame_base_change s), SpecialLinearGroup.map (ValuedPolynomials_1.derivation_frame_base_change s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, local_vojta_iff_mem_frame.1 (hg i j)⟩, ?_⟩, rfl⟩
  apply (ValuedPolynomials_1.derivation_frame_base_change s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe
private def PolynomialSLRepresentation.rep {n : ℕ} (R : PolynomialSLRepresentation K W n) : ValuedPolynomials_1.SubmoduleLimitModel K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (special_linear_element a), fun a b => by rw [ValuedPolynomials_1.special_linear_element_add, map_mul], R.representation_eq_sum_smul⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (elementary_sl_matrix a), fun a b => by rw [ValuedPolynomials_1.elementary_matrix_add, map_mul], R.unipotent_expansion⟩
  left_action_eq _ := rfl
  right_action_eq _ := rfl
private theorem PolynomialSLRepresentation.exists_intertwining_automorphism [Infinite K] {n : ℕ} (R : PolynomialSLRepresentation K W n) (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (special_linear_element α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (elementary_sl_matrix β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (diagonal_unit t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hu, wed_100, hd, hc⟩ := R.rep.exists_extrema_of_bounded_zpow F
  let Θ := LinearMap.tensorProductEnd K F W
  have hΘ : ∀ (r : F) (T : Module.End K W), Θ (r ⊗ₜ T) = r • T.baseChange F := fun _ _ => rfl
  have h_loc_1054 : ∀ g, (((Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ) g).1 = Θ (ϱ g).1 := fun _ => rfl
  refine ⟨(Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ, fun g => ?_, fun a => ?_, fun b => ?_, fun t => ?_⟩
  · rw [h_loc_1054, hc, ValuedPolynomials_1.coe_algebra_map_generated, hΘ, one_smul]; rfl
  · rw [h_loc_1054, hu, ValuedPolynomials_1.ExponentialOperatorSystem.coordinate_dichotomy_fst, ValuedPolynomials_1.ExponentialOperatorSystem.exists_etale_chart_auxiliary, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [h_loc_1054, wed_100, ValuedPolynomials_1.ExponentialOperatorSystem.coordinate_dichotomy_fst, ValuedPolynomials_1.ExponentialOperatorSystem.exists_etale_chart_auxiliary, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [h_loc_1054, hd, R.rep.torus_action_tensor_sum _ (fun i => -2 * i - 1) R.π R.torus_weight_expansion, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΘ, Units.val_zpow_eq_zpow_val]
theorem PolynomialSLRepresentation.exists_extrema_of_bounded_zpow [Infinite K] {n : ℕ} (R : PolynomialSLRepresentation K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 = (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (elementary_sl_matrix β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (diagonal_unit t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, local_vojta_condition s (g i j)) → ∀ S, R.UniformTestBounds S →
        ∀ w ∈ place_subalgebra_1 s S, (ϱ g).1 w ∈ place_subalgebra_1 s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, local_vojta_condition (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, specializes_to c w x → specializes_to c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hu, wed_100, hd⟩ := R.exists_intertwining_automorphism (RatFunc K)
  refine ⟨ϱ, hc, wed_100, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_common_number_field g hg
    clear hg
    induction g using special_linear_induction_local with
    | hl a =>
      intro w hw
      rw [ValuedPolynomials_1.map_special_linear_element, hu]
      exact pla_100 a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw
      rw [ValuedPolynomials_1.map_elementary_sl_matrix, wed_100]
      exact pla_100 a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw
      rw [map_mul, map_mul]
      exact hg _ (hh w hw)
  · obtain ⟨g, rfl⟩ := exists_common_number_field g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (ValuedPolynomials_1.ev c) g := by
      ext i j
      exact (hg i j).2
    clear hg
    induction g using special_linear_induction_local with
    | hl a =>
      intro w x hw
      rw [ValuedPolynomials_1.map_special_linear_element, ValuedPolynomials_1.map_special_linear_element, hu, R.representation_eq_sum_smul]
      exact hw.specializes_to_endomorphism_polynomial a _ _
    | hu a =>
      intro w x hw
      rw [ValuedPolynomials_1.map_elementary_sl_matrix, ValuedPolynomials_1.map_elementary_sl_matrix, wed_100, R.unipotent_expansion]
      exact hw.specializes_to_endomorphism_polynomial a _ _
    | hm g h hg hh =>
      intro w x hw
      rw [map_mul, map_mul, map_mul, map_mul]
      exact hg _ _ (hh w x hw)
end Ari_102.PrimeLocalAnalysis
