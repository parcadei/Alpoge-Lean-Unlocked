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

theorem inf_scalar_kernel_eq_bot_1 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toint_102.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ exi_108 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.subspace_correspondence_inf_matrix (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((span_power_le_iff (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.exists_monic_annihilator_of_commute ℓ _ hK q hq, transform_bot_1]
  exact map_le_iff_le_comap_1.2 inf_le_right
theorem inf_kernel_eq_bot_of_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toint_102.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ exi_108 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := exists_factorial_matrix_inverse ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (inf_scalar_kernel_eq_bot_1 A ℓ hq hX).le)
  rw [← e, ← matrix_pullback_comp]
  exact monotone_setoid_comap t bot_le
theorem rel_map_of_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toint_102.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_map_of_disjoint_kernel t (inf_kernel_eq_bot_of_injective A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem mul_vec_injective_of_det_ne_zero {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem relation_map_eq {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toint_102.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (map_monomial_1 p h) (map_pow_le_pow_1 p _),
    rel_map_of_injective A ℓ (mul_vec_injective_of_det_ne_zero hp) (origin_mem_unit_cone_1 _) hY]
theorem scalar_index_eq_padic_valuation {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.exists_monic_annihilator_of_commute ℓ _ (origin_mem_unit_cone_1 _) q hq, relation_power_factorization _ (Nat.cast_nonneg _)]
  simp
theorem scalar_comap_reindex {R : Type} [CommRing R] {M : int_102.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).exi_108 (reindex_matrix R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      arithmeticAction_1 M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [binary_map_apply_eq_sum, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (map_pow_le_pow_1 _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, aeval_mem_submodule_pow.2 fun _ => aeval_mem_submodule_pow.1 hx i, ?_⟩
    funext u
    simp [matrix_action_smul, one_matrix_action, reindex_matrix_action, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), aeval_mem_submodule_pow.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using aeval_mem_submodule_pow.1 hz ()
      · simpa [hk] using aeval_mem_submodule_pow.1 hy k
    · have := congrFun e ()
      simp only [matrix_action_smul, one_matrix_action, reindex_matrix_action, Pi.smul_apply] at this
      simp [hact, this]
theorem rel_map_eq_padic_val_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← ring_map_comp_compatible, relation_map_eq A ℓ ha ((A.pl ℓ).T.matrix_mem_1 b _ (origin_mem_unit_cone_1 _)) (map_pow_le_pow_1 b _)]
  refine matrix_induction_transvections (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.map_one_1, RelativeSubmoduleMeasure.rel_self]
  · have hsplit : reindex_matrix ℤ (fun _ : Unit => i) * (reindex_matrix ℤ fun _ : Unit => i).transpose = 1 :=
      reindex_mul_transpose (Function.injective_of_subsingleton _)
    rw [scalar_comap_reindex, RelativeSubmoduleMeasure.rel_inf_right, ← RelativeSubmoduleMeasure.rel_map_eq_rel_preimage, map_id_pow hsplit, scalar_index_eq_padic_valuation A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [map_id_pow hinv, RelativeSubmoduleMeasure.rel_self, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end Ari_102.polynomial_matrix_compatibility
