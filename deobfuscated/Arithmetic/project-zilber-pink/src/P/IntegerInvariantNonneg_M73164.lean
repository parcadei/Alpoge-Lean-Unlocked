import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open scoped NumberField BigOperators
open NumberField w_arith.translated_modular_norm

namespace log_residue_norm_and_arithmetic_bounds

variable {F : Type} [Field F] [NumberField F]

theorem log_max_one_nonneg (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem max_one_pos (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem log_max_le_iff_le_exp (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (max_one_pos t)

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x := log_max_one_nonneg _

theorem max_one_mul_le {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (max_one_pos a).le)

theorem height_prod_le_add (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (max_one_pos _).ne' (max_one_pos _).ne']
  refine Real.log_le_log (max_one_pos _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (max_one_mul_le (house_nonneg _))

theorem commutator_size_add_le (x y : 𝓞 F) : lie_hom_of_commutator (x + y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y + 1 := by
  unfold lie_hom_of_commutator
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (max_one_pos _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (max_one_pos _) (max_one_pos _)).ne',
          Real.log_mul (max_one_pos _).ne' (max_one_pos _).ne']
    _ ≤ _ := by linarith

theorem norm_neg_2 (x : 𝓞 F) : lie_hom_of_commutator (-x) = lie_hom_of_commutator x := by
  unfold lie_hom_of_commutator
  push_cast
  simp only [house, map_neg, norm_neg]

theorem abs_norm_le_house_pow_finrank (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem log_residue_norm_nonneg (x : 𝓞 F) : 0 ≤ log_residue_norm x :=
  div_nonneg (log_max_one_nonneg _) (Nat.cast_nonneg _)

theorem log_residue_norm_le (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold log_residue_norm w_arith.derivation_finset_prod lie_hom_of_commutator
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (max_one_pos _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (abs_norm_le_house_pow_finrank (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem residue_norm_le_order_bound {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : log_residue_norm x ≤ log_residue_norm y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold log_residue_norm w_arith.derivation_finset_prod
  refine div_le_div_of_nonneg_right (Real.log_le_log (max_one_pos _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem commutator_height_le (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    lie_hom_of_commutator (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold lie_hom_of_commutator
  rw [log_max_le_iff_le_exp, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem number_field_prime_constant_nonneg : 0 ≤ number_field_prime_constant F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold number_field_prime_constant log_discriminant
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem height_sum_le_add_card {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, lie_hom_of_commutator (f i) ≤ X) : lie_hom_of_commutator (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((log_max_le_iff_le_exp _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold lie_hom_of_commutator
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (max_one_pos _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem lie_hom_sum {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, lie_hom_of_commutator (f i) ≤ X) : lie_hom_of_commutator (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, lie_hom_of_commutator (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := commutator_height_le (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [height_prod_le_add (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end log_residue_norm_and_arithmetic_bounds

open log_residue_norm_and_arithmetic_bounds in
theorem number_field_finite_estimate : prime_norm_bound_hypothesis := by
  intro F _ _ x y
  exact ⟨log_residue_norm_nonneg x, log_residue_norm_le x, height_prod_le_add x y, commutator_size_add_le x y, norm_neg_2 x,
    fun hy hxy => residue_norm_le_order_bound hy hxy, fun N X hX hN => commutator_height_le N hX hN,
    number_field_prime_constant_nonneg, fun f X hX hf => ⟨height_sum_le_add_card f hX hf, lie_hom_sum f hf⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
