import P.DistLeOfRareResidueError_M31223

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem cast_tensor_identity {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    exists_lift_of_reduction b (cast_int_matrix S t) = cast_int_matrix R (matrix_tensor_identity n t) := by
  ext k i
  simp only [exists_lift_of_reduction, matrix_tensor_identity, cast_int_matrix, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem exists_lift_of_reduction_mul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : exists_lift_of_reduction b (t * s) = exists_lift_of_reduction b t * exists_lift_of_reduction b s := by
  ext k i
  simp only [exists_lift_of_reduction, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem lift_of_reduction_add {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    exists_lift_of_reduction b (t + t') = exists_lift_of_reduction b t + exists_lift_of_reduction b t' := by
  ext k i
  simp [exists_lift_of_reduction]

omit [Fintype n] in
theorem select_option_prod_map (f : κ → ι) : matrix_tensor_identity n (complexity_select_option ℤ f) = complexity_select_option ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrix_tensor_identity, complexity_select_option, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem matrix_tensor_identity_smul_one [DecidableEq ι] (q : ℤ) : matrix_tensor_identity n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrix_tensor_identity, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem repr_integral_basis_cast {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem lift_integer_matrix_eq_cast {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    exists_lift_of_reduction b (integer_matrix_to_field t) = cast_int_matrix ℚ (exists_lift_of_reduction ω t) := by
  ext k i
  simp only [exists_lift_of_reduction, integer_matrix_to_field, cast_int_matrix, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← repr_integral_basis_cast b_eq]
  rfl

end w_arith.AllDegreesForm_1

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

section h_arg_9496
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem reduction_select_option {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    exists_lift_of_reduction b (complexity_select_option 𝔽 f) = complexity_select_option ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [exists_lift_of_reduction, complexity_select_option, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end h_arg_9496

namespace SubobjectReindexing
variable {T T' : Closed_1} {n : Type} [Fintype n] [DecidableEq n] (h : SubobjectReindexing T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]

theorem principal_part_basis_iff_transport (S : T'.Sub ι) : T'.PrincipalPartBasis S ↔ T.PrincipalPartBasis (h.e ι S) := by
  unfold Closed_1.PrincipalPartBasis
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.exists_uniform_valuation_bound_of_is_algebraic, ← h.exists_uniform_valuation_bound_of_is_algebraic, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem transported_rank_eq_card_mul_rank (S : T'.Sub ι) : T.exi_111 (h.e ι S) = Fintype.card n * T'.exi_111 S := by
  unfold Closed_1.exi_111
  rw [← h.o ι, ← h.exists_uniform_valuation_bound_of_is_algebraic, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem prime_condition_of_integral_family {ℓ : ℕ} (hT : T.matrix_measure_condition ℓ) : T'.matrix_measure_condition ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrix_tensor_identity_smul_one, h.exists_uniform_valuation_bound_of_is_algebraic]
  exact hT _ ((h.mem S).1 hS) q hq

theorem extension_sum_index_submodule (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.sum_index_submodule S') = (h.e ι S).exi_108 (complexity_select_option ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').exi_108 (complexity_select_option ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, (h.e _).map_inf, h.comap, h.comap, select_option_prod_map, select_option_prod_map]

theorem map_origin_eq_pow : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [int_102.Sub.pow_unit_1] using h.o Unit

end SubobjectReindexing

namespace RestrictionOfScalarsMeasure
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : Fin_101.{0} ℚ}
  {N : Fin_101.{0} 𝔽} (st : RestrictionOfScalarsMeasure b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem extension_sum_index_submodule (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.sum_index_submodule S') = (st.e ι S).exi_108 (complexity_select_option ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').exi_108 (complexity_select_option ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, map_inf, st.comap, st.comap, reduction_select_option, reduction_select_option]

theorem transport_matrix_tensor_identity (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (cast_int_matrix 𝔽 t)) = (st.e ι S).map (cast_int_matrix ℚ (matrix_tensor_identity n t)) := by
  rw [st.map, cast_tensor_identity]

theorem transport_commutes_with_tensor_preimage (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.exi_108 (cast_int_matrix 𝔽 t)) = (st.e κ S).exi_108 (cast_int_matrix ℚ (matrix_tensor_identity n t)) := by
  rw [st.comap, cast_tensor_identity]

end RestrictionOfScalarsMeasure

theorem map_smul_one_eq_self {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [int_102.Sub.coe_map_eq_map_arithmetic_action, arithmetic_action_smul, arithmetic_action_one_eq_id, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end w_arith.AllDegreesForm_1

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed_1}
  (h : SubobjectReindexing (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def NumberFieldScalarExtension.subobject_order_map (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.disjoint_average_norm_dist_bounds ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.disjoint_average_norm_dist_bounds ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace NumberFieldScalarExtension

@[simp] theorem embedding_map_compatibility (S : E.B.M.Sub ι) : h.e ι (E.subobject_order_map ℓ h ι S) = A.disjoint_average_norm_dist_bounds ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem subobject_order_map_preserves_measure (S : E.B.M.Sub ι) : T'.PrincipalPartBasis (E.subobject_order_map ℓ h ι S) ∧ T'.exi_111 (E.subobject_order_map ℓ h ι S) =
    Fin_101.eta_100 S := by
  refine ⟨(h.principal_part_basis_iff_transport _).2 (by rw [embedding_map_compatibility]; exact (A.prime_congruence_1 ℓ _).1), ?_⟩
  have key := h.transported_rank_eq_card_mul_rank (E.subobject_order_map ℓ h ι S)
  rw [embedding_map_compatibility, (A.prime_congruence_1 ℓ _).2, E.st.eta_100] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem subobject_map_sum (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subobject_order_map ℓ h (ι ⊕ κ) (S.sum_index_submodule S') = (E.subobject_order_map ℓ h ι S).sum_index_submodule (E.subobject_order_map ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.extension_sum_index_submodule, embedding_map_compatibility, embedding_map_compatibility, embedding_map_compatibility, E.st.extension_sum_index_submodule, ← top_inf_eq ((E.st.e ι S).exi_108 _),
    ← FiniteMatrix_5.cast_int_selection_matrix (R := ℚ), ← FiniteMatrix_5.cast_int_selection_matrix (R := ℚ), A.local_lattice_map_eq_inf, A.local_lattice_map_eq_inf,
    show A.disjoint_average_norm_dist_bounds ℓ ⊤ = _ from (A.prime_measure_data_1 ℓ).image_top_eq_power A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  have h1 := (int_102.Sub.mem_selection_preimage_iff.1 hx.1)
  have h2 := (int_102.Sub.mem_selection_preimage_iff.1 hx.2)
  rw [int_102.Sub.aeval_mem_submodule_pow]
  rintro ⟨j | j, m⟩
  · exact int_102.Sub.aeval_mem_submodule_pow.1 ((A.prime_congruence_1 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact int_102.Sub.aeval_mem_submodule_pow.1 ((A.prime_congruence_1 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem subobject_map_inf (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subobject_order_map ℓ h ι (S ⊓ S'.exi_108 (cast_int_matrix 𝔽 t)) =
        E.subobject_order_map ℓ h ι S ⊓ (E.subobject_order_map ℓ h κ S').exi_108 t := by
  apply (h.e ι).injective
  rw [embedding_map_compatibility, map_inf, E.st.transport_commutes_with_tensor_preimage, A.local_lattice_map_eq_inf, map_inf, h.comap, embedding_map_compatibility, embedding_map_compatibility]

theorem action_subobject_map (a : T'.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.exists_universal_polynomial_system ℓ).app g (h.e ι S))
    (g : configuration_permutation_subgroup prime_measure_index) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.subobject_order_map ℓ h ι S) =
        E.subobject_order_map ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, embedding_map_compatibility, embedding_map_compatibility, A.finite_set_identity_at_prime, E.act]

theorem relative_matrix_error_bound (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.subobject_order_map ℓ h κ (S.map (cast_int_matrix 𝔽 t)))
        ((E.subobject_order_map ℓ h ι S).map t) =
      A.local_matrix_error ℓ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.subobject_order_map ℓ h κ (S.map (cast_int_matrix 𝔽 t))) ((E.subobject_order_map ℓ h ι S).map t)
  rw [Fintype.card_fin, embedding_map_compatibility, h.map, embedding_map_compatibility, E.st.transport_matrix_tensor_identity] at key
  exact key

end NumberFieldScalarExtension
end w_arith.AllDegreesForm_1

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace SubobjectReindexing
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : Closed_1} (h : SubobjectReindexing T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def matrix_image (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (exists_lift_of_reduction ω t))

theorem matrix_image_int_cast (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.matrix_image ω (cast_int_matrix (𝓞 𝔽) t) X =
    X.map t := by
  have hc : cast_int_matrix ℤ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) = matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [matrix_image, cast_tensor_identity, hc, ← h.map, OrderIso.symm_apply_apply]

theorem matrix_image_mul (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrix_image ω (t * s) X = h.matrix_image ω t (h.matrix_image ω s X) := by
  rw [matrix_image, matrix_image, matrix_image, OrderIso.apply_symm_apply, int_102.Sub.ring_map_comp_compatible, exists_lift_of_reduction_mul]

theorem matrix_image_sup (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.matrix_image ω t (X ⊔ X') = h.matrix_image ω t X ⊔ h.matrix_image ω t X' := by
  rw [matrix_image, matrix_image, matrix_image, (h.e ι).map_sup, int_102.Sub.subspace_correspondence_map_sup, (h.e κ).symm.map_sup]

theorem matrix_image_add_le (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrix_image ω (t + t') X ≤ h.matrix_image ω t X ⊔ h.matrix_image ω t' X := by
  rw [matrix_image, matrix_image, matrix_image, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, lift_of_reduction_add]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [witt_action_add]
  exact add_mem (int_102.Sub.le_iff_pointwise.1 le_sup_left (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩))
    (int_102.Sub.le_iff_pointwise.1 le_sup_right (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩))

end SubobjectReindexing

namespace NumberFieldScalarExtension
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed_1}
  (h : SubobjectReindexing (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_image_subobject_map_le (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.matrix_image ω t (E.subobject_order_map ℓ h ι S) ≤ E.subobject_order_map ℓ h κ (S.map (integer_matrix_to_field t)) := by
  change (h.e κ).symm ((h.e ι (E.subobject_order_map ℓ h ι S)).map (exists_lift_of_reduction ω t)) ≤
    (h.e κ).symm (A.disjoint_average_norm_dist_bounds ℓ (E.st.e κ (S.map (integer_matrix_to_field t))))
  rw [embedding_map_compatibility, (h.e κ).symm.le_iff_le, E.st.map, lift_integer_matrix_eq_cast E.b_eq]
  exact A.local_subspace_map ℓ _ _

end NumberFieldScalarExtension
end w_arith.AllDegreesForm_1

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldScalarExtension
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed_1}
  (h : SubobjectReindexing (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem lift_scalar_matrix_eq (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (cast_int_matrix ℚ (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : integer_matrix_to_field (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [integer_matrix_to_field]
  rw [← lift_integer_matrix_eq_cast E.b_eq, ← E.st.map, ht, map_smul_one_eq_self hc']

private theorem scalar_matrix_norm_le (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S)).map (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S) := by
  have key := A.local_subspace_map ℓ (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [lift_scalar_matrix_eq E c hc S] at key

private theorem map_integral_scalar_compatibility (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a)) =
      (A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S)).map (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set RootCorootAxioms := A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.prime_congruence_1 ℓ (E.st.e Unit S)).1
  have hC : RootCorootAxioms ∈ T.C _ := hpure.1
  have h_mem_1787 : O ∈ T.C _ := Closed_1.origin_mem_unit_cone_1
  refine le_antisymm ?_ (le_inf (scalar_matrix_norm_le E ℓ a ha S) (int_102.Sub.map_monomial_1 _ hpure.2.1))
  set Y := RootCorootAxioms ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.matrix_mem_1 R O h_mem_1787)
  set Z := O ⊓ Y.exi_108 R
  have int_109 : Z ∈ T.C _ := T.subspace_correspondence_inf_matrix R O h_mem_1787 Y hY
  have h_loc_1991 : Z.map R = Y := by
    rw [int_102.Sub.map_inf_comap]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have h_lt_1251 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a')
  have h_loc_4634 : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        cast_int_matrix (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, cast_int_matrix,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show exists_lift_of_reduction ω _ * exists_lift_of_reduction ω _ = _
    rw [← exists_lift_of_reduction_mul, e1, cast_tensor_identity, matrix_tensor_identity_smul_one]
    exact Matrix.ext fun i j => by simp only [cast_int_matrix, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) Z := A.prime_condition_of_integral_family ℓ Z int_109 q hq
  have h2 : RootCorootAxioms ⊓ O.map (q • 1) = T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) RootCorootAxioms := by
    rw [A.prime_condition_of_integral_family ℓ O h_mem_1787 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ RootCorootAxioms ⊓ O.map (q • 1) := by
    rw [← h_loc_4634, ← int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.ring_map_comp_compatible, h_loc_1991]
    exact le_inf ((int_102.Sub.map_monomial_1 _ inf_le_left).trans (scalar_matrix_norm_le E ℓ a' h_lt_1251 S))
      (int_102.Sub.map_monomial_1 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← h_loc_1991]
  exact int_102.Sub.map_monomial_1 _ ((Closed_1.transform_le_transform_iff _ int_109 hC).1 h3)

theorem scalar_index_eq_norm_valuation (hs : E.subobject_predicate_condition fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.subobject_order_map ℓ h Unit S) (h.matrix_image ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * Fin_101.eta_100 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [DenseRationalPlaceSystem.local_matrix_error] at hidx
  rw [lift_scalar_matrix_eq E a ha S] at hidx
  have hrel := h.rel (E.subobject_order_map ℓ h Unit S) (h.matrix_image ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have pri_108 : h.e Unit (h.matrix_image ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [SubobjectReindexing.matrix_image, OrderIso.apply_symm_apply, h.map_origin_eq_pow]
  rw [E.embedding_map_compatibility, pri_108, ← (A.pl ℓ).T.rel_inf_right,
    map_integral_scalar_compatibility E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * Fin_101.eta_100 S =
      padicValInt ℓ (Algebra.norm ℤ a) * Fin_101.eta_100 S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel

end NumberFieldScalarExtension
end w_arith.AllDegreesForm_1

end

end
