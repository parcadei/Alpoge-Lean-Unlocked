import P.DistLeOfRareResidueError_M67198

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

universe u

section h_arg_13936
variable {K G T : Type} [Field K] [CommRing G]

private theorem span_character_evaluations (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra eva_108
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 eva_108)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0)) (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def finite_row_stack {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : Fin_101.{u} K}

private theorem stable_subspace_matrix_map (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ} (int_109 : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (finite_row_stack s R) = int_102.Sub.wei_100 fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), arithmeticAction_1 M.W (R τ) x = fun k => arithmeticAction_1 M.W (finite_row_stack s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact int_102.Sub.mem_weighted_product_iff.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => int_102.Sub.variable_pow_eq_sum_iff_map.1 (int_102.Sub.mem_weighted_product_iff.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        arithmeticAction_1 M.W (R τ) w = (if τ = σ then (1 : K) else 0) • arithmeticAction_1 M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, arithmeticAction_1 M.W (R τ) w = v τ • arithmeticAction_1 M.W (R τ) (z σ) := by
        intro v wed_100
        induction wed_100 using Submodule.span_induction with
        | mem v wed_100 =>
          obtain ⟨a, rfl⟩ := wed_100
          exact ⟨arithmeticAction_1 M.W (ρ a) (z σ), int_109 a ⟨z σ, hz σ, rfl⟩, fun τ => by rw [← matrix_mul_action_eq_comp_apply, hR, matrix_action_smul]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ wed_100 hv' =>
          obtain ⟨w, hw, e⟩ := wed_100
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw', fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ wed_100 =>
          obtain ⟨w, hw, e⟩ := wed_100
          exact ⟨c • w, Z.1.smul_mem c hw, fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [span_character_evaluations s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem invariant_subspace_character_decomposition (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ} (int_109 : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (int_102.Sub.wei_100 fun τ : s => Z'.map (R τ)) (int_102.Sub.wei_100 fun τ : s => Z.map (R τ)) :=
        (RelativeSubmoduleMeasure.rel_product_eq_sum _ _ _).symm
    _ = M.rel (Z'.map (finite_row_stack s R)) (Z.map (finite_row_stack s R)) := by
        rw [stable_subspace_matrix_map s χ hχ R ρ hR hZ', stable_subspace_matrix_map s χ hχ R ρ hR int_109]
    _ ≤ M.rel Z' Z := RelativeSubmoduleMeasure.rel_map_le _ _ _ _

end h_arg_13936


section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem scalar_matrix_lift_entry {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    exists_lift_of_reduction b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k = i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [exists_lift_of_reduction]
  · simp [exists_lift_of_reduction, h]

private theorem cast_int_matrix_mul_1 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : cast_int_matrix L (s * t) = cast_int_matrix L s * cast_int_matrix L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem cast_tensor_identity {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℤ) :
    exists_lift_of_reduction b (cast_int_matrix 𝔽 t) = cast_int_matrix ℚ (matrix_tensor_identity n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [exists_lift_of_reduction, matrix_tensor_identity, cast_int_matrix, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem integral_basis_coordinates {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem lift_scalar_matrix_cast {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    exists_lift_of_reduction b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) = cast_int_matrix ℚ (exists_lift_of_reduction ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [scalar_matrix_lift_entry, cast_int_matrix, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← integral_basis_coordinates hb]
    push_cast
    rfl
  · simp

private theorem lift_scalar_mul_tensor {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    exists_lift_of_reduction ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t =
      matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t * exists_lift_of_reduction ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, scalar_matrix_lift_entry, matrix_tensor_identity, mul_comm]

private theorem reduce_lift_matrix (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    residue_basis_matrix ω π κ * cast_int_matrix (prime_field_alg_closure π.1) (exists_lift_of_reduction ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) = π.exists_residue_specialization a • residue_basis_matrix ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.exists_residue_specialization (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : prime_field_alg_closure π.1) = π.exists_residue_specialization a * π.exists_residue_specialization (ω j) := by
    have h1 : ∀ j', π.exists_residue_specialization (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : prime_field_alg_closure π.1) =
        π.exists_residue_specialization ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, residue_basis_matrix, scalar_matrix_lift_entry, cast_int_matrix, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, residue_basis_matrix, scalar_matrix_lift_entry, cast_int_matrix, h]

private theorem reduce_tensor_identity (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    cast_int_matrix (prime_field_alg_closure π.1) t * residue_basis_matrix ω π ι = residue_basis_matrix ω π κ * cast_int_matrix (prime_field_alg_closure π.1) (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, residue_basis_matrix, matrix_tensor_identity, cast_int_matrix, mul_comm]

end Extension

section Stable
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω)

private theorem scalar_lift_measure_le {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (cast_int_matrix ℚ (exists_lift_of_reduction ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← lift_scalar_matrix_cast E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_smul, one_matrix_action]
  exact U.1.smul_mem _ hx

private theorem reduced_scalar_map_le (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (cast_int_matrix (prime_field_alg_closure P) (exists_lift_of_reduction ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.relation_bound_map_int_matrix P _ _).1.trans ((A.red P).monotone (scalar_lift_measure_le E U a))

end Stable

theorem prime_linear_independence_theorem : subspace_invariance := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (cast_int_matrix 𝔽 t)) = (E.st.e ι S).map (cast_int_matrix ℚ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, cast_tensor_identity]
  refine le_trans ?_ (A.relation_bound_map_int_matrix P (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* witt_vector_ring P, E.dist_le_of_rare_residue_error ⟨P, τ⟩ (S.map (cast_int_matrix 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (cast_int_matrix ℚ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t)))).map (residue_basis_matrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumberFieldScalarExtension.dist_le_of_rare_residue_error, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* witt_vector_ring P, (E.dist_le_of_rare_residue_error ⟨P, τ⟩ S).map (cast_int_matrix _ t) =
      ((A.red P (E.st.e ι S)).map (cast_int_matrix (prime_field_alg_closure P) (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t))).map (residue_basis_matrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumberFieldScalarExtension.dist_le_of_rare_residue_error, int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, reduce_tensor_identity]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (cast_int_matrix ℚ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t)))).map
      (cast_int_matrix (prime_field_alg_closure P) (exists_lift_of_reduction ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (cast_int_matrix ℚ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact reduced_scalar_map_le E P _ a
  have int_109 : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map (cast_int_matrix (prime_field_alg_closure P) (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t))).map
      (cast_int_matrix (prime_field_alg_closure P) (exists_lift_of_reduction ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (cast_int_matrix (prime_field_alg_closure P) (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul_1, lift_scalar_mul_tensor, cast_int_matrix_mul_1, ← int_102.Sub.ring_map_comp_compatible]
    exact int_102.Sub.map_monomial_1 _ (reduced_scalar_map_le E P S a)
  refine invariant_subspace_character_decomposition s (fun τ => Pair.exists_residue_specialization ⟨P, τ⟩) ?_ (fun τ => residue_basis_matrix ω ⟨P, τ⟩ κ)
    (fun a => cast_int_matrix (prime_field_alg_closure P) (exists_lift_of_reduction ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) (fun τ a => reduce_lift_matrix ⟨P, τ⟩ a)
    int_109 hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end w_arith.AllDegreesForm_1
