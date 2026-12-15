module
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain.ConvexProjectionFamily
open Matrix Module w_arith.V.weighted_order_bound

theorem exists_nonzero_maximal_minor {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, hlo_136, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (hlo_136.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_linIndep_29 : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h_linIndep_29)).ne_zero

variable {K : Type} [Field K] [CharZero K]

theorem finite_derivation_apply {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K) (x : K) :
    (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def coordinate_representation_binop {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) : Fin r → Derivation ℚ K K :=
  fun a => ∑ c, B a c • v c

theorem coordinate_representation_binop_apply {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) (a : Fin r) (x : K) :
    coordinate_representation_binop B v a x = ∑ c, B a c * v c x := by
  simp only [coordinate_representation_binop, finite_derivation_apply, Derivation.smul_apply, smul_eq_mul]

theorem derivation_matrix_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    coordinate_representation_binop A (coordinate_representation_binop B v) = coordinate_representation_binop (A * B) v := by
  funext a
  simp only [coordinate_representation_binop, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem derivation_matrix_one {r : ℕ} (v : Fin r → Derivation ℚ K K) : coordinate_representation_binop 1 v = v := by
  funext a
  simp [coordinate_representation_binop, Matrix.one_apply, ite_smul]

theorem span_coordinate_representation_le {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (coordinate_representation_binop B v)) ≤ Submodule.span K (Set.range v) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem span_change_of_basis {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (hAB : A * B = 1) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (coordinate_representation_binop B v)) = Submodule.span K (Set.range v) := by
  refine le_antisymm (span_coordinate_representation_le B v) ?_
  have h := span_coordinate_representation_le A (coordinate_representation_binop B v)
  rwa [derivation_matrix_mul, hAB, derivation_matrix_one] at h

theorem lie_bracket_smul_smul (f g : K) (u w : Derivation ℚ K K) :
    ⁅f • u, g • w⁆ = (f * g) • ⁅u, w⁆ + (f * u g) • w - (g * w f) • u := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
    Derivation.add_apply, Derivation.sub_apply]
  ring

theorem lie_span_closed {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (wed_100 : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span K (Set.range v)) {u w : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) (hw : w ∈ Submodule.span K (Set.range v)) :
    ⁅u, w⁆ ∈ Submodule.span K (Set.range v) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  rw [sum_lie]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [lie_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [lie_bracket_smul_smul]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (wed_100 a b))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

end w_arith.V.weighted_order_bound.MatrixImplicationChain.ConvexProjectionFamily

namespace w_arith.V.weighted_order_bound.MatrixImplicationChain
open Matrix Module w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.MatrixImplicationChain.ConvexProjectionFamily

theorem matrix_polynomial_criterion : polynomial_family_of_lift := by
  intro expansion 𝒮 X r v wed_100
  classical
  obtain ⟨⟨hκ, hli⟩, h_loc_19016⟩ := wed_100
  have h_loc_16134 : FieldExtensionData.derivation_coordinate_condition X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let E : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have h_loc_15349 : ∀ y, E y = ∑ a, x a * v a y := fun y => by
      simp only [E, finite_derivation_apply, Derivation.smul_apply, smul_eq_mul]
    have h_loc_5765 : ∀ y ∈ X.κ, E y = 0 := fun y hy => by
      rw [h_loc_15349]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hE : E = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis h_loc_16134 E h_loc_5765]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [h_loc_15349, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hE a
  obtain ⟨f, hf⟩ := exists_nonzero_maximal_minor M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have h_mem_1466 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [h_mem_1466, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  let v' := coordinate_representation_binop A⁻¹ v
  have h_loc_5183 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [coordinate_representation_binop_apply]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have h_loc_16179 : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [finite_derivation_apply, Derivation.smul_apply, smul_eq_mul, h_loc_5183, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hlo_136 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    span_change_of_basis A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have house_zero_2 : ∀ E ∈ Submodule.span X.K (Set.range v'), (∀ b, E (X.T (f b)) = 0) → E = 0 := by
    intro E hE hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hE
    have hβ : β = 0 := funext fun b => (h_loc_16179 β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    hlo_136 ▸ Submodule.subset_span ⟨a, rfl⟩
  refine ⟨v', ⟨fun a x hx => ?_, ?_⟩, hlo_136, fun a b => house_zero_2 _ ?_ fun d => ?_⟩
  · rw [coordinate_representation_binop_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    rw [← h_loc_16179 g b, hg, Derivation.zero_apply]
  · rw [hlo_136]
    exact lie_span_closed v h_loc_19016 (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, h_loc_5183, h_loc_5183]
    split_ifs <;> simp

theorem finite_submodule_estimate : derivation_bound_of_eq_span := by
  intro 𝒮 X Φ r v v' μ wed_100 hlo_136 h_loc_24452
  classical
  obtain ⟨e, he, hs⟩ := h_loc_24452
  have hg : ∀ a, ∃ c : Fin r → X.K, ∑ b, c b • v' b = v a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (hlo_136 ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose g hg using hg
  have dif_105 : (Matrix.of g).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc0
    have hsum : ∑ a, c a • v a = 0 := by
      calc ∑ a, c a • v a = ∑ b, (c ᵥ* Matrix.of g) b • v' b := by
            simp only [← hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [hc]
    funext a
    exact Fintype.linearIndependent_iff.1 wed_100.2 c hsum a
  refine ⟨e * (Matrix.of g).map X.ι, ?_, fun a => ?_⟩
  · have is_unit_of_matrix_base_change : ((Matrix.of g).map X.ι).det = X.ι (Matrix.of g).det := (RingHom.map_det X.ι _).symm
    rw [det_mul, is_unit_of_matrix_base_change]
    exact mul_ne_zero he ((map_ne_zero X.ι).2 dif_105)
  · have h_loc_24996 : (fun f => (e * (Matrix.of g).map X.ι) *ᵥ X.derivation_eval_quotient v' f) = fun f => e *ᵥ X.derivation_eval_quotient v f := by
      funext f
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext a
      simp only [MonicPolynomialSystem.derivation_eval_quotient, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      rw [← hg a, finite_derivation_apply, Finset.sum_div, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul]
    rw [h_loc_24996]
    exact hs a

end w_arith.V.weighted_order_bound.MatrixImplicationChain
