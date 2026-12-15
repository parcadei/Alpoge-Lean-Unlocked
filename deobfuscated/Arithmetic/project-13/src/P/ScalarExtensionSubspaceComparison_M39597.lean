import P.DistLeOfRareResidueError_M31223

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

namespace ResidueDegree

private theorem cast_int_matrix_mul (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : cast_int_matrix R (s * t) = cast_int_matrix R s * cast_int_matrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem cast_int_matrix_one_1 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    cast_int_matrix R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem cast_int_selection_matrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : cast_int_matrix R (complexity_select_option ℤ f) =
    complexity_select_option R f :=
  modular_condition_map (Int.castRingHom R) f

private theorem cast_transpose_selection_matrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    cast_int_matrix R (Matrix.transpose (complexity_select_option ℤ f)) = Matrix.transpose (complexity_select_option R f) := by
  show (Matrix.transpose (complexity_select_option ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (cast_int_selection_matrix R f)

private theorem inverse_selection_mul_selection (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    complexity_select_option R e.symm * complexity_select_option R e = 1 := by
  rw [selection_matrix_mul_1, e.self_comp_symm, selection_complexity_id]

private theorem selection_matrix_mul_symm_1 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    complexity_select_option R e * complexity_select_option R e.symm = 1 := by
  rw [selection_matrix_mul_1, e.symm_comp_self, selection_complexity_id]

private theorem reduction_map_of_split_matrix (A : DenseRationalPlaceSystem) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (polynomial_criterion_of_level_bounds : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (cast_int_matrix ℚ t)) = (A.red P X).map (cast_int_matrix _ t) := by
  refine le_antisymm ?_ (A.relation_bound_map_int_matrix P t X).1
  have h := (A.relation_bound_map_int_matrix P s (X.map (cast_int_matrix ℚ t))).1
  rw [int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul, hst, cast_int_matrix_one_1, int_102.Sub.map_one_1] at h
  calc A.red P (X.map (cast_int_matrix ℚ t))
      = ((A.red P (X.map (cast_int_matrix ℚ t))).map (cast_int_matrix _ s)).map (cast_int_matrix _ t) := by
        rw [int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul, polynomial_criterion_of_level_bounds, cast_int_matrix_one_1, int_102.Sub.map_one_1]
    _ ≤ (A.red P X).map (cast_int_matrix _ t) := int_102.Sub.map_monomial_1 _ h

private theorem reduction_select_option_1 (A : DenseRationalPlaceSystem) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.exi_108 (complexity_select_option ℚ e)) = (A.red P Z).exi_108 (complexity_select_option _ e) := by
  classical
  rw [← int_102.Sub.map_eq_comap_of_inverse_2 (inverse_selection_mul_selection ℚ e) (selection_matrix_mul_symm_1 ℚ e),
    ← int_102.Sub.map_eq_comap_of_inverse_2 (inverse_selection_mul_selection _ e) (selection_matrix_mul_symm_1 _ e), ← cast_int_selection_matrix,
    reduction_map_of_split_matrix A P (selection_matrix_mul_symm_1 ℤ e) (inverse_selection_mul_selection ℤ e), cast_int_selection_matrix]

private theorem complexity_select_product {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : exists_lift_of_reduction b (complexity_select_option S f) =
        complexity_select_option R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [exists_lift_of_reduction, complexity_select_option]
    · simp [exists_lift_of_reduction, complexity_select_option, h', Ne.symm h']
  · simp [exists_lift_of_reduction, complexity_select_option, h]

private theorem arithmetic_action_slice {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (prime_field_alg_closure π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : arithmeticAction_1 W (residue_basis_matrix ω π ι) x i = ∑ j,
        π.exists_residue_specialization (ω j) • x (i, j) := by
  classical
  rw [binary_map_apply_eq_sum, Fintype.sum_prod_type]
  simp [residue_basis_matrix, ite_smul]

private theorem residue_specialization_mul_eq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : prime_field_alg_closure π.1) * π.exists_residue_specialization (ω a) = π.exists_residue_specialization y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem reduce_lift_matrix {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    residue_basis_matrix ω π κ * cast_int_matrix (prime_field_alg_closure π.1) (exists_lift_of_reduction ω t) = t.map π.exists_residue_specialization * residue_basis_matrix ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [residue_basis_matrix, exists_lift_of_reduction, cast_int_matrix, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← residue_specialization_mul_eq ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem lift_integer_matrix_eq_cast {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : exists_lift_of_reduction E.b (integer_matrix_to_field t) = cast_int_matrix ℚ (exists_lift_of_reduction ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [exists_lift_of_reduction, integer_matrix_to_field, cast_int_matrix, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem column_action_transpose_selection {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    arithmeticAction_1 W (Matrix.transpose (complexity_select_option R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [binary_map_apply_eq_sum]
  by_cases h : j' = j
  · subst h; simp [complexity_select_option, Matrix.transpose_apply]
  · simp [complexity_select_option, Matrix.transpose_apply, h]

private theorem reduction_weighted_product (A : DenseRationalPlaceSystem) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (int_102.Sub.wei_100 fun _ : J => U) = int_102.Sub.wei_100 fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine int_102.Sub.mem_weighted_product_iff.2 fun j => ?_
    have hU : (int_102.Sub.wei_100 fun _ : J => U).map (complexity_select_option ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [action_select_eq_comp]
      exact int_102.Sub.mem_weighted_product_iff.1 hy j
    have hle : (A.red P (int_102.Sub.wei_100 fun _ : J => U)).map (complexity_select_option _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← cast_int_selection_matrix]
      refine le_trans (A.relation_bound_map_int_matrix P _ _).1 ((A.red P).monotone ?_)
      rwa [cast_int_selection_matrix]
    have := hle ⟨x, hx, rfl⟩
    rwa [action_select_eq_comp] at this
  · intro x hx
    have hx' : x = ∑ j, arithmeticAction_1 (A.res P).M.W (Matrix.transpose (complexity_select_option (prime_field_alg_closure P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, column_action_transpose_selection]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (complexity_select_option ℚ fun i : ι => (i, j))) ≤ int_102.Sub.wei_100 fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine int_102.Sub.mem_weighted_product_iff.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [column_action_transpose_selection] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [column_action_transpose_selection, h]
    have hle : (A.red P U).map (Matrix.transpose (complexity_select_option _ fun i : ι => (i, j))) ≤
        A.red P (int_102.Sub.wei_100 fun _ : J => U) := by
      rw [← cast_transpose_selection_matrix]
      refine le_trans (A.relation_bound_map_int_matrix P _ _).1 ((A.red P).monotone ?_)
      rwa [cast_transpose_selection_matrix]
    exact hle ⟨_, int_102.Sub.mem_weighted_product_iff.1 hx j, rfl⟩

private theorem map_residue_basis_eq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : int_102.{0} (prime_field_alg_closure π.1)} (V : M.Sub Unit) :
    (int_102.Sub.wei_100 fun _ : Fin (finrank ℚ 𝔽) => V).map (residue_basis_matrix ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : arithmeticAction_1 M.W (residue_basis_matrix ω π Unit) x = ∑ j, π.exists_residue_specialization (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [arithmetic_action_slice]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (int_102.Sub.mem_weighted_product_iff.1 hx j)
  · intro v wed_100
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : prime_field_alg_closure π.1) • v p.1, int_102.Sub.mem_weighted_product_iff.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : prime_field_alg_closure π.1) wed_100
    · funext i
      rw [arithmetic_action_slice]
      calc ∑ j, π.exists_residue_specialization (ω j) • ((ω.repr 1 j : ℤ) : prime_field_alg_closure π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : prime_field_alg_closure π.1) * π.exists_residue_specialization (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [residue_specialization_mul_eq, map_one, one_smul]

private theorem scalar_extension_subspace_comparison {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.dist_le_of_rare_residue_error π (S.sum_index_submodule S' : E.B.M.Sub (ι ⊕ κ)) = (E.dist_le_of_rare_residue_error π S).sum_index_submodule (E.dist_le_of_rare_residue_error π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.sum_index_submodule S') = ((E.st.e ι S).sum_index_submodule (E.st.e κ S')).exi_108 (complexity_select_option ℚ e) := by
    rw [int_102.Sub.sum_index_submodule_eq_inf, map_inf, E.st.comap, E.st.comap, complexity_select_product, complexity_select_product]
    ext x
    simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_sum_index_submodule_iff]
    rfl
  simp only [NumberFieldScalarExtension.dist_le_of_rare_residue_error]
  rw [hY, reduction_select_option_1, A.scalar_extension_subspace_comparison]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := int_102.Sub.mem_sum_index_submodule_iff.1 (int_102.Sub.mem_selection_preimage_iff.1 hx)
    refine int_102.Sub.mem_sum_index_submodule_iff.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [arithmetic_action_slice, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', wed_100, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact int_102.Sub.mem_selection_preimage_iff.2 (int_102.Sub.mem_sum_index_submodule_iff.2 ⟨hu, wed_100⟩)
    · funext s
      rcases s with i | k
      · calc _ = arithmeticAction_1 _ (residue_basis_matrix ω π ι) u i := by rw [arithmetic_action_slice, arithmetic_action_slice]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = arithmeticAction_1 _ (residue_basis_matrix ω π κ) u' k := by rw [arithmetic_action_slice, arithmetic_action_slice]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end ResidueDegree

open ResidueDegree in
theorem arithmetic_prime_theorem : prime_ideal_condition_4 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => scalar_extension_subspace_comparison E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [NumberFieldScalarExtension.dist_le_of_rare_residue_error]
    rw [E.act, A.specialize_action, ← ((A.res π.1).act.hom g).map_polynomial_action]
  · simp only [NumberFieldScalarExtension.dist_le_of_rare_residue_error]
    rw [E.st.map, lift_integer_matrix_eq_cast]
    calc ((A.red π.1 (E.st.e ι S)).map (residue_basis_matrix ω π ι)).map (t.map π.exists_residue_specialization)
        = ((A.red π.1 (E.st.e ι S)).map (cast_int_matrix _ (exists_lift_of_reduction ω t))).map (residue_basis_matrix ω π κ) := by
          rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, reduce_lift_matrix]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (cast_int_matrix ℚ (exists_lift_of_reduction ω t)))).map (residue_basis_matrix ω π κ) :=
          int_102.Sub.map_monomial_1 _ (A.relation_bound_map_int_matrix π.1 _ _).1
  · simp only [NumberFieldScalarExtension.dist_le_of_rare_residue_error]
    rw [E.ext_of_sum_coordinates, reduction_weighted_product, map_residue_basis_eq]

end w_arith.AllDegreesForm_1
