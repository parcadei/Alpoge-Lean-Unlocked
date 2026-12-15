import P.ValuationPatchCover_M24180

section

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F}
namespace IntegralBasisLocalModel

theorem local_integral_basis_consequence (h : IntegralBasisLocalModel (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toint_102.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.rel_map_le (exists_lift_of_reduction ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem integral_basis_local_bound (h : IntegralBasisLocalModel (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toint_102.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic s X) = (B.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.exists_uniform_valuation_bound_of_is_algebraic, P.exists_uniform_valuation_bound_of_is_algebraic, h.e_op, ← polynomial_matrix_compatibility.map_end_pow_apply (t := exists_lift_of_reduction ω t) (hX := (P.mem X).1 hX)]

end IntegralBasisLocalModel

end w_arith.AllDegreesForm_1

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F}
namespace PrimeLocalModels

private theorem prime_operator_mono (B : PrimeLocalModels A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toint_102.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem operation_zero_eq_bot (B : PrimeLocalModels A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toint_102.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrix_identity_at_prime ℓ (0 : Matrix κ ι ℤ) S
  rw [int_102.Sub.map_zero_matrix] at h
  simpa [cast_int_matrix] using h

private theorem op_sum_le_sup (B : PrimeLocalModels A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toint_102.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [operation_zero_eq_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem integer_matrix_scalar_factorization {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = cast_int_matrix (𝓞 F) (reindex_matrix ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * cast_int_matrix (𝓞 F) (reindex_matrix ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, reindex_matrix, cast_int_matrix, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem op_pow_le_of_patch_cover (B : PrimeLocalModels A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.ValuationPatchCover ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [integer_matrix_scalar_factorization, B.op_mul, B.op_mul, B.matrix_identity_at_prime, B.matrix_identity_at_prime]
  have height_bihomogeneous_le : (n.pt.1.pow ι).map (reindex_matrix ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [int_102.Sub.pow_unit_1] using int_102.Sub.map_pow_le_pow_1 (reindex_matrix ℤ fun _ : Unit => i) n.pt.1
  have aev_102 := (prime_operator_mono B ℓ _ height_bihomogeneous_le).trans (hn (t k i))
  refine (int_102.Sub.map_monomial_1 _ aev_102).trans ?_
  simpa [int_102.Sub.pow_unit_1] using int_102.Sub.map_pow_le_pow_1 (reindex_matrix ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)

end PrimeLocalModels

end w_arith.AllDegreesForm_1

end

end

section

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

end

end
