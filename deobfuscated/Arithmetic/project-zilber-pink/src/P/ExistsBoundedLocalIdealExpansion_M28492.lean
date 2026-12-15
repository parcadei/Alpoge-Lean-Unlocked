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
def local_vojta_condition (s : OnePoint K) (r : RatFunc K) : Prop :=
  s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def place_subalgebra_1 (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, local_vojta_condition s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def specializes_to (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem local_vojta_iff_mem_frame {s : OnePoint K} {r : RatFunc K} :
    local_vojta_condition s r ↔ r ∈ ValuedPolynomials_1.derivation_frame_base_change s :=
  ValuedPolynomials_1.mem_regular_locus_iff.symm
private theorem tensor_mem_place_subalgebra {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W}
    (hr : r ∈ ValuedPolynomials_1.derivation_frame_base_change s) (hx : x ∈ S) : r ⊗ₜ x ∈ place_subalgebra_1 s S :=
  Submodule.subset_span ⟨r, x, local_vojta_iff_mem_frame.2 hr, hx, rfl⟩
private theorem dual_evaluation_mem_derivation_frame {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ place_subalgebra_1 s S) :
    ValuedPolynomials_1.weight_bound_of_log_separation (RatFunc K) f w ∈ ValuedPolynomials_1.derivation_frame_base_change s := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, x, hr, -, rfl⟩ := h
    rw [ValuedPolynomials_1.dual_evaluation_tmul]
    exact ValuedPolynomials_1.derivation_frame_smul _ (local_vojta_iff_mem_frame.1 hr)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower]; exact ValuedPolynomials_1.derivation_frame_smul a h
theorem specializes_to.plane_interpolation_bound {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : specializes_to c w x)
    (h' : specializes_to c w x') : x = x' := by
  obtain ⟨v, wed_100, rfl⟩ := h
  obtain ⟨v', hv', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e := congrArg (ValuedPolynomials_1.weight_bound_of_log_separation (RatFunc K) f) e
  simp only [map_add, map_smul, ValuedPolynomials_1.dual_evaluation_tmul, smul_eq_mul,
    RatFunc.smul_eq_C_mul, mul_one] at e
  refine ValuedPolynomials_1.constant_eq_zero_of_local_divisibility (sub_mem (dual_evaluation_mem_derivation_frame f hv') (dual_evaluation_mem_derivation_frame f wed_100)) ?_
  rw [map_sub, map_sub]; linear_combination e
def PolynomialSLRepresentation.UniformTestBounds {n : ℕ} (R : PolynomialSLRepresentation K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem smul_base_change_mem_place_subalgebra {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ ValuedPolynomials_1.derivation_frame_base_change s) {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ place_subalgebra_1 s S) : r • T.baseChange (RatFunc K) w ∈ place_subalgebra_1 s S := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r', x, hr', hx, rfl⟩ := h
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    exact tensor_mem_place_subalgebra (mul_mem hr (local_vojta_iff_mem_frame.1 hr')) (hT x hx)
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ a h
private theorem pla_100 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ ValuedPolynomials_1.derivation_frame_base_change s) (N : ℕ) {T : ℕ → Module.End K W}
    (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ place_subalgebra_1 s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ place_subalgebra_1 s S := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun l _ => smul_base_change_mem_place_subalgebra (pow_mem hr l) (hT l) hw
private theorem specializes_to.exists_bounded_local_ideal_expansion (c : K) : specializes_to c (0 : RatFunc K ⊗[K] W) 0 :=
  ⟨0, zero_mem _, by simp⟩
private theorem specializes_to.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : specializes_to c w x)
    (h' : specializes_to c w' x') : specializes_to c (w + w') (x + x') := by
  obtain ⟨v, wed_100, rfl⟩ := h
  obtain ⟨v', hv', rfl⟩ := h'
  exact ⟨v + v', add_mem wed_100 hv', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
private theorem specializes_to.specializes_to_smul_base_change {c : K} (r : ValuedPolynomials_1.derivation_frame_base_change (c : OnePoint K))
    (T : Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : specializes_to c w x) :
    specializes_to c (r.1 • T.baseChange (RatFunc K) w) (ValuedPolynomials_1.ev c r • T x) := by
  obtain ⟨v, wed_100, rfl⟩ := h
  obtain ⟨r', hr', hr⟩ := ValuedPolynomials_1.constant_coeff_of_separable r
  have key : r.1 ⊗ₜ[K] T x =
      1 ⊗ₜ (ValuedPolynomials_1.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', RatFunc.smul_eq_C_mul, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, ← add_tmul, ← hr]
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) v, add_mem
    (tensor_mem_place_subalgebra hr' Submodule.mem_top)
    (smul_base_change_mem_place_subalgebra r.2 (fun _ _ => Submodule.mem_top) wed_100), ?_⟩
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm r.1, smul_add, add_assoc]
private theorem specializes_to.specializes_to_endomorphism_polynomial {c : K} (r : ValuedPolynomials_1.derivation_frame_base_change (c : OnePoint K)) (N : ℕ)
    (T : ℕ → Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : specializes_to c w x) :
    specializes_to c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, ValuedPolynomials_1.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using specializes_to.exists_bounded_local_ideal_expansion (W := W) c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    simpa [map_pow] using ih.add (h.specializes_to_smul_base_change (r ^ N) (T N))
private theorem special_linear_induction_local {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (special_linear_element a)) (hu : ∀ a, p (elementary_sl_matrix a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h0 : special_linear_element (0 : A) = 1 :=
    ValuedPolynomials_1.special_linear_ext (by simp [ValuedPolynomials_1.coe_lower_unipotent, Matrix.one_fin_two])
  have hu0 : elementary_sl_matrix (0 : A) = 1 :=
    ValuedPolynomials_1.special_linear_ext (by simp [ValuedPolynomials_1.coe_upper_unipotent, Matrix.one_fin_two])
  have hg : g ∈ Subgroup.closure (Set.range (special_linear_element (A := A)) ∪ Set.range elementary_sl_matrix) := by
    rw [special_linear_generators_closure]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← ValuedPolynomials_1.special_linear_element_add, add_neg_cancel, h0])]
      exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← ValuedPolynomials_1.elementary_matrix_add, add_neg_cancel, hu0])]
      exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
private theorem exists_common_number_field {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, local_vojta_condition s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (ValuedPolynomials_1.derivation_frame_base_change s),
      SpecialLinearGroup.map (ValuedPolynomials_1.derivation_frame_base_change s).subtype g' = g := by
  let M : Matrix (Fin 2) (Fin 2) (ValuedPolynomials_1.derivation_frame_base_change s) :=
    fun i j => ⟨g i j, local_vojta_iff_mem_frame.1 (hg i j)⟩
  have hM : (ValuedPolynomials_1.derivation_frame_base_change s).subtype.mapMatrix M = g := Matrix.ext fun _ _ => rfl
  refine ⟨⟨M, Subtype.ext ?_⟩, ValuedPolynomials_1.special_linear_ext hM⟩
  show (ValuedPolynomials_1.derivation_frame_base_change s).subtype M.det = 1
  rw [RingHom.map_det, hM, g.2]
private def PolynomialSLRepresentation.rep {n : ℕ} (R : PolynomialSLRepresentation K W n) :
    ValuedPolynomials_1.SubmoduleLimitModel K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (special_linear_element a),
    fun a b => by rw [ValuedPolynomials_1.special_linear_element_add, map_mul], R.representation_eq_sum_smul⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (elementary_sl_matrix a),
    fun a b => by rw [ValuedPolynomials_1.elementary_matrix_add, map_mul], R.unipotent_expansion⟩
  left_action_eq _ := rfl
  right_action_eq _ := rfl
private def endomorphism_base_change (F : Type) [Field F] [Algebra K F] :
    F ⊗[K] Module.End K W →ₐ[F] Module.End F (F ⊗[K] W) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (Module.End.baseChangeHom K F W)
    fun _ _ => Algebra.commute_algebraMap_left _ _
private theorem endomorphism_base_change_tmul (F : Type) [Field F] [Algebra K F] (a : F) (T : Module.End K W) :
    endomorphism_base_change F (a ⊗ₜ T) = a • T.baseChange F := by simp only [endomorphism_base_change, Algebra.smul_def]; rfl
private theorem PolynomialSLRepresentation.exists_intertwining_automorphism [Infinite K] {n : ℕ} (R : PolynomialSLRepresentation K W n) (F : Type)
    [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (special_linear_element α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (elementary_sl_matrix β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (diagonal_unit t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hl, hu, hd, hc⟩ := (PolynomialSLRepresentation.rep R).exists_extrema_of_bounded_zpow F
  refine ⟨(Units.map (endomorphism_base_change (K := K) (W := W) F : F ⊗[K] Module.End K W →* _)).comp ϱ,
    fun g => ?_, fun α => ?_, fun β => ?_, fun t => ?_⟩
  · simp [hc, endomorphism_base_change_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hl, ValuedPolynomials_1.ExponentialOperatorSystem.coordinate_dichotomy_fst,
      ValuedPolynomials_1.ExponentialOperatorSystem.exists_etale_chart_auxiliary, MonoidHom.coe_coe, map_sum, endomorphism_base_change_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hu, ValuedPolynomials_1.ExponentialOperatorSystem.coordinate_dichotomy_fst,
      ValuedPolynomials_1.ExponentialOperatorSystem.exists_etale_chart_auxiliary, MonoidHom.coe_coe, map_sum, endomorphism_base_change_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hd, MonoidHom.coe_coe,
      (PolynomialSLRepresentation.rep R).torus_action_tensor_sum _ (fun i => -2 * i - 1) R.π R.torus_weight_expansion t, map_sum, endomorphism_base_change_tmul,
      Units.val_zpow_eq_zpow_val]
theorem PolynomialSLRepresentation.exists_extrema_of_bounded_zpow [Infinite K] {n : ℕ} (R : PolynomialSLRepresentation K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →*
        (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 =
          (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (elementary_sl_matrix β)).1 =
        ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (diagonal_unit t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n,
          (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, local_vojta_condition s (g i j)) →
        ∀ S, R.UniformTestBounds S →
        ∀ w ∈ place_subalgebra_1 s S, (ϱ g).1 w ∈ place_subalgebra_1 s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
        (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, local_vojta_condition (c : OnePoint K) (g i j) ∧
          g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, specializes_to c w x → specializes_to c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hl, hu, hd⟩ := R.exists_intertwining_automorphism (RatFunc K)
  refine ⟨ϱ, hc, hu, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g', rfl⟩ := exists_common_number_field g hg
    clear hg
    induction g' using special_linear_induction_local with
    | hl a =>
      intro w hw; rw [ValuedPolynomials_1.map_special_linear_element, hl]
      exact pla_100 a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw; rw [ValuedPolynomials_1.map_elementary_sl_matrix, hu]
      exact pla_100 a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw; rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply]; exact hg _ (hh w hw)
  · obtain ⟨g', rfl⟩ := exists_common_number_field g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (ValuedPolynomials_1.ev c) g' :=
      ValuedPolynomials_1.special_linear_ext (Matrix.ext fun i j => (hg i j).2)
    clear hg
    induction g' using special_linear_induction_local with
    | hl a =>
      intro w x h; simp only [ValuedPolynomials_1.map_special_linear_element, hl, R.representation_eq_sum_smul]; exact h.specializes_to_endomorphism_polynomial a _ _
    | hu a =>
      intro w x h; simp only [ValuedPolynomials_1.map_elementary_sl_matrix, hu, R.unipotent_expansion]; exact h.specializes_to_endomorphism_polynomial a _ _
    | hm g h hg hh =>
      intro w x hw; simp only [map_mul, Units.val_mul, Module.End.mul_apply]
      exact hg _ _ (hh _ _ hw)
end Ari_102.PrimeLocalAnalysis
