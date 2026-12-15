import P.LocalIntegralBasisConsequence_M58867

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F}
namespace IntegralBasisLocalModel

theorem integral_basis_local_residue_bound (h : IntegralBasisLocalModel (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.type_a_weight_parity_condition y) :
    B.ValuationPatchCover ℓ ((B.pl ℓ).exists_fixed_tripotent_of_idempotent y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have h_loc_5499 := v.finite_range_condition y.exists_maximal_ideal_of_valuation (Mri_100.finite_range_scaled_steps hy.1 _)
  change B.op ℓ t (v.filtration_point y.exists_maximal_ideal_of_valuation).pt.1 ≤ (v.filtration_point y.exists_maximal_ideal_of_valuation).pt.1
  set N := (v.filtration_point y.exists_maximal_ideal_of_valuation).pt.1
  have hS : ∀ S, B.op ℓ t (v.disjoint_average_norm_dist_bounds S) ≤ v.disjoint_average_norm_dist_bounds S := fun S => by
    rw [← B.pointwise_eq ℓ S]
    refine (B.matrix_bound ℓ t S).trans (B.disjoint_average_norm_dist_bounds ℓ |>.monotone ?_)
    have ht : integer_matrix_to_field t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, integer_matrix_to_field]
    rw [ht]
    exact (int_102.Sub.map_smul_le _ _ S).trans_eq (int_102.Sub.map_one_1 S)
  have hC : ∀ S, B.op ℓ t (v.disjoint_average_norm_dist_bounds S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.matrix_mem_1 _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds (y.exists_maximal_ideal_of_valuation.step β))) ≤ N := fun β => by
    rw [h.integral_basis_local_bound ℓ t (-β) (v.pure _).1]
    exact ((v.T.transform_le_transform_iff (-β) (hC _) (v.pure _).1).2 (hS _)).trans (h_loc_5499.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 h_loc_5499
  have h2 := (int_102.Sub.map_comap_galois_connection (exists_lift_of_reduction ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end IntegralBasisLocalModel

end w_arith.AllDegreesForm_1
