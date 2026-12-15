import P.PrimeOperatorMono_M22051

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F}
namespace IntegralBasisLocalModel

private theorem matrix_op_one (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : (B.pl ℓ).T.toint_102.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.matrix_identity_at_prime ℓ (1 : Matrix ι ι ℤ) X
  rw [int_102.Sub.map_one_1] at h
  simpa [cast_int_matrix] using h

private theorem op_left_inverse (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (h_loc_16547 : t' * t = 1) (X : (B.pl ℓ).T.toint_102.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, h_loc_16547, matrix_op_one]

private theorem prime_operator_mono (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toint_102.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def local_matrix_order_iso (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_loc_16547 : t' * t = 1) : (B.pl ℓ).T.toint_102.Sub ι ≃o (B.pl ℓ).T.toint_102.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := op_left_inverse ℓ h_loc_16547
  right_inv := op_left_inverse ℓ (mul_eq_one_comm.1 h_loc_16547)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, prime_operator_mono ℓ t⟩
    simpa only [Equiv.coe_fn_mk, op_left_inverse ℓ h_loc_16547] using prime_operator_mono ℓ t' h

private theorem local_subspace_map (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (h_loc_16547 : t' * t = 1) (S : B.M.Sub ι) : B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t)) = B.op ℓ t (B.disjoint_average_norm_dist_bounds ℓ S) := by
  refine le_antisymm ?_ (B.matrix_bound ℓ t S)
  have hS : (S.map (integer_matrix_to_field t)).map (integer_matrix_to_field t') = S := by
    rw [int_102.Sub.ring_map_comp_compatible, integer_matrix_to_field, integer_matrix_to_field, ← Matrix.map_mul, h_loc_16547,
        Matrix.map_one _ (map_zero _) (map_one _),
      int_102.Sub.map_one_1]
  calc B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t))
      = B.op ℓ t (B.op ℓ t' (B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t)))) :=
        (op_left_inverse ℓ (mul_eq_one_comm.1 h_loc_16547) _).symm
    _ ≤ B.op ℓ t (B.disjoint_average_norm_dist_bounds ℓ ((S.map (integer_matrix_to_field t)).map (integer_matrix_to_field t'))) := prime_operator_mono ℓ t (B.matrix_bound ℓ t' _)
    _ = B.op ℓ t (B.disjoint_average_norm_dist_bounds ℓ S) := by rw [hS]

private theorem integral_basis_local_estimate (h : IntegralBasisLocalModel (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (h_loc_16547 : t' * t = 1) (X Y : (B.pl ℓ).T.toint_102.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.local_integral_basis_consequence ℓ t X Y) ?_
  have := h.local_integral_basis_consequence ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [op_left_inverse ℓ h_loc_16547, op_left_inverse ℓ h_loc_16547] at this

private theorem patch_action_fixes_power (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (h_loc_16547 : t' * t = 1) (n : B.X ℓ) (hn : B.ValuationPatchCover ℓ n) : B.op ℓ t (n.pt.1.pow ι) =
        n.pt.1.pow ι := by
  refine le_antisymm (B.op_pow_le_of_patch_cover ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) :=
        (op_left_inverse ℓ (mul_eq_one_comm.1 h_loc_16547) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := prime_operator_mono ℓ t (B.op_pow_le_of_patch_cover ℓ t' n hn)

theorem integral_basis_local_prime_bound (h : IntegralBasisLocalModel (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (h_loc_16547 : t' * t = 1) (hn : B.ValuationPatchCover ℓ n) :
    B.local_subspace_mass ℓ (S.map (integer_matrix_to_field t) : B.M.Sub ι) n = B.local_subspace_mass ℓ S n := by
  have hX := (B.prime_congruence_1 ℓ S).1.1
  unfold PrimeLocalModels.local_subspace_mass Closed_1.relative_subobject_weight
  rw [local_subspace_map ℓ h_loc_16547]
  congr 1
  funext φ
  unfold Closed_1.exists_common_coordinate_indexing
  rw [← h.integral_basis_local_bound ℓ t (-φ) hX]
  conv_lhs => rw [← patch_action_fixes_power ℓ h_loc_16547 n hn]
  have hinf := (local_matrix_order_iso ℓ h_loc_16547).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.disjoint_average_norm_dist_bounds ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, integral_basis_local_estimate h ℓ h_loc_16547, integral_basis_local_estimate h ℓ h_loc_16547]

end IntegralBasisLocalModel

end w_arith.AllDegreesForm_1
