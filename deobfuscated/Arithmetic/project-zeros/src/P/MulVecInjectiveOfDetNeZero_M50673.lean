module

public import P.SubspaceDegree_M33392
public import P.ExistsGroupFactorization_M64209
import P.ExistsFactorialMatrixInverse_M26866

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102.polynomial_matrix_compatibility
open int_102 int_102.Sub
variable (A : DenseRationalPlaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem inf_scalar_kernel_eq_bot_1 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toint_102.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ exi_108 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have h0 := (A.pl ℓ).T.bot_mem' ι
  have hK := (A.pl ℓ).T.subspace_correspondence_inf_matrix (q • (1 : Matrix ι ι ℤ)) X hX ⊥ h0
  refine le_bot_iff.1 ((span_power_le_iff (padicValInt ℓ q) hK h0).1 ?_)
  rw [← A.exists_monic_annihilator_of_commute ℓ _ hK q hq, transform_bot_1]
  exact (map_monomial_1 _ inf_le_right).trans (map_comap_le_1 _ _)

theorem inf_kernel_eq_bot_of_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X : (A.pl ℓ).T.toint_102.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ exi_108 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, hst⟩ := exists_factorial_matrix_inverse ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (inf_scalar_kernel_eq_bot_1 A ℓ hq hX).le)
  rw [← hst, ← matrix_pullback_comp]
  exact monotone_setoid_comap t bot_le

theorem rel_map_of_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X Y : (A.pl ℓ).T.toint_102.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_map_of_disjoint_kernel t (inf_kernel_eq_bot_of_injective A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem mul_vec_injective_of_det_ne_zero {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := by
  intro v w h
  by_contra hvw
  refine hp (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hvw, ?_⟩)
  rw [Matrix.mulVec_sub, h, sub_self]

theorem relation_map_eq {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toint_102.Sub ι}
    (hY : Y ∈ (A.pl ℓ).T.C ι) (h : Y ≤ (A.pl ℓ).T.o.pow ι) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) +
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (map_monomial_1 p h) (map_pow_le_pow_1 p _),
    rel_map_of_injective A ℓ (mul_vec_injective_of_det_ne_zero hp) (origin_mem_unit_cone_1 _) hY]

theorem scalar_index_eq_padic_valuation {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.exists_monic_annihilator_of_commute ℓ _ (origin_mem_unit_cone_1 _) q hq, relation_power_factorization _ (Nat.cast_nonneg _)]
  simp

theorem scalar_comap_reindex {R : Type} [CommRing R] {M : int_102.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).exi_108 (reindex_matrix R fun _ => i) := by
  have hd : ∀ x : ι → M.W, arithmeticAction_1 M.W (Matrix.diagonal (Function.update 1 i q)) x =
      fun k => Function.update (1 : ι → R) i q k • x k := fun x => funext fun k => by
    simp [binary_map_apply_eq_sum, Matrix.diagonal_apply, ite_smul]
  refine ext_apply_of_mem fun y => ⟨?_, fun ⟨hy, u, hu, e⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨map_pow_le_pow_1 _ U ⟨x, hx, rfl⟩, fun _ => x i, aeval_mem_submodule_pow.2 fun _ => aeval_mem_submodule_pow.1 hx i, ?_⟩
    funext; simp [matrix_action_smul, reindex_matrix_action, hd]
  · refine ⟨Function.update y i (u ()), aeval_mem_submodule_pow.2 fun k => ?_, funext fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using aeval_mem_submodule_pow.1 hu ()
      · simpa [hk] using aeval_mem_submodule_pow.1 hy k
    · by_cases hk : k = i
      · subst hk; simpa [hd, matrix_action_smul, reindex_matrix_action] using congrFun e ()
      · simp [hd, hk]

theorem rel_map_eq_padic_val_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let f (a : Matrix ι ι ℤ) := (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a)
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← ring_map_comp_compatible, (A.pl ℓ).T.rel_add (map_monomial_1 a (map_pow_le_pow_1 b _)) (map_pow_le_pow_1 a _),
      rel_map_of_injective A ℓ (mul_vec_injective_of_det_ne_zero ha) (origin_mem_unit_cone_1 _)
        ((A.pl ℓ).T.matrix_mem_1 b _ (origin_mem_unit_cone_1 _))]
  refine matrix_induction_transvections (fun a => f a = (padicValInt ℓ a.det : ℕ)) ?_ (fun i q hq => ?_)
    (fun i j c hij => ?_) (fun a b ha hb complex_linear_part_basis antilinear_part_eq => ?_) (fun c a hc ha aeval_tower_eq_eval_map h_arg_13668 => ?_) hp
  · simp [f, (A.pl ℓ).T.ree_100]
  · simp only [f]
    rw [scalar_comap_reindex, (A.pl ℓ).T.rel_inf_right, ← (A.pl ℓ).T.rel_map_eq_rel_preimage,
      Sub.map_id_pow (reindex_mul_transpose fun _ _ _ => Subsingleton.elim _ _), scalar_index_eq_padic_valuation A ℓ hq]
    simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
  · have e : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      simp [Matrix.transvection_mul_transvection_same, hij]
    simp [f, Sub.map_id_pow e, (A.pl ℓ).T.ree_100, Matrix.det_transvection_of_ne i j hij]
  · rw [split a b ha, complex_linear_part_basis, antilinear_part_eq, Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have h1 : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
    rw [← Matrix.one_mul a, ← Matrix.smul_mul, split _ _ h1, aeval_tower_eq_eval_map, Matrix.det_mul,
      padicValInt.mul h1 ha, Nat.cast_add] at h_arg_13668
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h_arg_13668

end Ari_102.polynomial_matrix_compatibility
