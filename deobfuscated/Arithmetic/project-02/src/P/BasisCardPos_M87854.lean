import P.DistLeOfRareResidueError_M67198
import P.MapBlockDiagonalProduct_M17221

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

private def basis_expansion_matrix {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem restrict_scalars_rational_matrix {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    exists_lift_of_reduction b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  ProjectiveMatrix.restrict_scalars_matrix_map b t

private theorem block_diagonal_matrix_map {M : Fin_101.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (int_102.Sub.wei_100 fun _ : J => B).exi_108 (Matrix.blockDiagonal fun _ : J => t) = int_102.Sub.wei_100 fun _ : J => B.exi_108 t :=
  int_102.Sub.ext fun x => by simp only [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_weighted_product_iff, ProjectiveMatrix.block_diagonal_action_apply]

namespace NumberFieldScalarExtension
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω)

private theorem basis_card_pos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem embedded_submodule_le_iff {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : Fin_101.eta_100 (S ⊓ T) = Fin_101.eta_100 S := by
    have h3 := congrArg Fin_101.eta_100 h1
    rw [E.st.eta_100, E.st.eta_100] at h3
    exact mul_left_cancel₀ basis_card_pos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (Fin_101.subspace_measure_strict_mono hlt).ne h2)

private theorem emi_100 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.embedded_submodule_le_iff.1 h.le) (E.embedded_submodule_le_iff.1 h.ge)

private theorem ext_bot {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.emi_100 (by rw [map_bot (E.st.e ι), E.ext_of_sum_coordinates]; exact int_102.Sub.weighted_product_bot)

private theorem exists_extension_infinite_place {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.emi_100 (by rw [map_inf (E.st.e ι), E.ext_of_sum_coordinates, E.ext_of_sum_coordinates, E.ext_of_sum_coordinates]; exact int_102.Sub.weighted_product_inf (fun _ => U) fun _ => V)

private theorem ext_sup_1 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.emi_100 (by rw [map_sup (E.st.e ι), E.ext_of_sum_coordinates, E.ext_of_sum_coordinates, E.ext_of_sum_coordinates]; exact int_102.Sub.weighted_product_sup (fun _ => U) fun _ => V)

private theorem ext_map_witt_lift {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.emi_100 (by rw [E.st.map, E.ext_of_sum_coordinates, E.ext_of_sum_coordinates, restrict_scalars_rational_matrix, ProjectiveMatrix.map_block_diagonal_product])

private theorem scalar_extension_matrix_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.exi_108 t) = (E.ext κ U).exi_108 (t.map (algebraMap ℚ 𝔽)) :=
  E.emi_100 (by rw [E.st.comap, E.ext_of_sum_coordinates, E.ext_of_sum_coordinates, restrict_scalars_rational_matrix, block_diagonal_matrix_map])

private theorem eventually_bounded_ratio_multiplier_1 {ι : Type} [Fintype ι] (U : A.M.Sub ι) : Fin_101.eta_100 (E.ext ι U) = Fin_101.eta_100 U := by
  have h := E.st.eta_100 (E.ext ι U)
  rw [E.ext_of_sum_coordinates, Fin_101.product_dimension_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ basis_card_pos.ne' h).symm

private theorem ext_preserves_product_indicator {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : Con_101.is_term_conditional_prod (E.ext ι U) (E.ext ι V) = Con_101.is_term_conditional_prod U V := by
  rw [Con_101.is_term_conditional_prod, Con_101.is_term_conditional_prod, ← E.ext_sup_1, ← E.exists_extension_infinite_place, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier,
    Fin_101.val_eq_ratio_multiplier, E.eventually_bounded_ratio_multiplier_1, E.eventually_bounded_ratio_multiplier_1]

private theorem map_scalar_matrix_le {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_smul, one_matrix_action]
  exact S.1.smul_mem c hx

private theorem sum_basis_repr_one_mul {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem extension_map_basis_expansion {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (basis_expansion_matrix E.b ι) = S := by
  refine E.emi_100 ?_
  rw [E.st.map, E.ext_of_sum_coordinates]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, wed_100, rfl⟩
    have key : Ari_102.arithmeticAction_1 A.M.W (exists_lift_of_reduction E.b (basis_expansion_matrix E.b ι)) v =
        ∑ m, Ari_102.arithmeticAction_1 A.M.W (exists_lift_of_reduction E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [binary_map_apply_eq_sum, Finset.sum_apply, exists_lift_of_reduction, basis_expansion_matrix, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (exists_lift_of_reduction E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.map_scalar_matrix_le _ S)
    exact hle ⟨_, int_102.Sub.mem_weighted_product_iff.1 wed_100 m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, int_102.Sub.mem_weighted_product_iff.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [binary_map_apply_eq_sum, exists_lift_of_reduction, basis_expansion_matrix, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), sum_basis_repr_one_mul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem generated_sublattice_restrict_scalars {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : int_102.GeneratedSublattice E.B.arithmetic_bounds_of_common_scale ι S) :
    int_102.GeneratedSublattice A.arithmetic_bounds_of_common_scale (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.ext_of_sum_coordinates]
    exact int_102.GeneratedSublattice.wei_100 fun _ => int_102.GeneratedSublattice.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact int_102.GeneratedSublattice.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem generated_sublattice_ext {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : int_102.GeneratedSublattice A.arithmetic_bounds_of_common_scale ι U) :
    int_102.GeneratedSublattice E.B.arithmetic_bounds_of_common_scale ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact int_102.GeneratedSublattice.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.ext_bot]; exact int_102.GeneratedSublattice.bot _
  | inf _ _ a b => rw [E.exists_extension_infinite_place]; exact a.inf b
  | sup _ _ a b => rw [E.ext_sup_1]; exact a.sup b
  | map t _ a => rw [E.ext_map_witt_lift]; exact a.map _
  | comap t _ a => rw [E.scalar_extension_matrix_map]; exact a.comap _

private theorem exists_controlled_lattice_approximation {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', int_102.GeneratedSublattice E.B.arithmetic_bounds_of_common_scale ι S' ∧ Con_101.is_term_conditional_prod S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (basis_expansion_matrix E.b ι), (E.generated_sublattice_ext hY).map _, ?_⟩
  calc Con_101.is_term_conditional_prod S ((E.ext _ Y).map (basis_expansion_matrix E.b ι))
      = Con_101.is_term_conditional_prod ((E.ext _ (E.st.e ι S)).map (basis_expansion_matrix E.b ι)) ((E.ext _ Y).map (basis_expansion_matrix E.b ι)) := by
        rw [E.extension_map_basis_expansion]
    _ ≤ Con_101.is_term_conditional_prod (E.ext _ (E.st.e ι S)) (E.ext _ Y) := Fin_101.controlled_product_with_indicator_map_le_1 _ _ _
    _ = Con_101.is_term_conditional_prod (E.st.e ι S) Y := E.ext_preserves_product_indicator _ _
    _ < ε := hd

end NumberFieldScalarExtension

theorem prime_matrix_theorem : number_field_prime_bounds := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.generated_sublattice_restrict_scalars h, fun _ _ _ h => E.generated_sublattice_ext h, fun _ _ S ε hε => E.exists_controlled_lattice_approximation S ε hε⟩

end w_arith.AllDegreesForm_1
