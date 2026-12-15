import Mathlib
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.satisfies_local_ideal_condition
open Finset Polynomial NumberField IntermediateField
open Module (finrank)

section
variable {F : Type} [Field F] {ν : AbsoluteValue F ℝ} (nonarchimedean_sum_le_one_mul : IsNonarchimedean ν)
def V : ValuationSubring F where
  carrier := {a | ν a ≤ 1}
  mul_mem' a b := (map_mul ν _ _).trans_le (mul_le_one₀ a (ν.nonneg _) b)
  one_mem' := (map_one ν).le
  add_mem' a b := (nonarchimedean_sum_le_one_mul _ _).trans (max_le a b)
  zero_mem' := (map_zero ν).trans_le zero_le_one
  neg_mem' a := (ν.map_neg _).trans_le a
  mem_or_inv_mem' a := (le_total (ν a) 1).imp id fun h => (map_inv₀ ν a).trans_le (inv_le_one_of_one_le₀ h)

theorem exists_residue_specialization (a : V nonarchimedean_sum_le_one_mul) : IsLocalRing.residue (V nonarchimedean_sum_le_one_mul) a = 0 ↔ ν a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not, isUnit_iff_exists_inv]
  refine ⟨fun ⟨b, e⟩ => ?_, fun h => ⟨⟨a⁻¹, (map_inv₀ ν a.1).trans_le (inv_le_one_of_one_le₀ h)⟩,
    Subtype.ext (mul_inv_cancel₀ (ν.ne_zero_iff.1 (one_pos.trans_le h).ne'))⟩⟩
  have : ν a * ν b = 1 := (map_mul ν _ _).symm.trans ((congrArg (fun x : V nonarchimedean_sum_le_one_mul => ν x) e).trans (map_one ν))
  exact this.ge.trans (mul_le_of_le_one_right (ν.nonneg _) b.2)

include nonarchimedean_sum_le_one_mul
theorem valuation_le_one_of_is_integral_int_1 {a : F} (h : IsIntegral ℤ a) : ν a ≤ 1 := by
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := V nonarchimedean_sum_le_one_mul))
  exact b.2

variable {p : ℕ} (hp : p.Prime) (h1 : ν p < 1)
include hp h1
theorem abs_charpoly_coeff_le : CharP (IsLocalRing.ResidueField (V nonarchimedean_sum_le_one_mul)) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue (V nonarchimedean_sum_le_one_mul)) p).symm.trans ((exists_residue_specialization nonarchimedean_sum_le_one_mul p).2 h1))
theorem dvd_of_common_eval_zero {z : ℤ} (h : ν z < 1) : (p : ℤ) ∣ z :=
  have := abs_charpoly_coeff_le nonarchimedean_sum_le_one_mul hp h1
  (CharP.intCast_eq_zero_iff (IsLocalRing.ResidueField (V nonarchimedean_sum_le_one_mul)) p z).1 ((map_intCast (IsLocalRing.residue (V nonarchimedean_sum_le_one_mul)) z).symm.trans ((exists_residue_specialization nonarchimedean_sum_le_one_mul z).2 h))
theorem mab_100 {a : F} (h : ν a ≤ 1) (e : ν (a - a ^ p) < 1) : ∃ z : ℤ, ν (a - z) < 1 := by
  have := abs_charpoly_coeff_le nonarchimedean_sum_le_one_mul hp h1
  have := Fact.mk hp
  have k := (exists_residue_specialization nonarchimedean_sum_le_one_mul (⟨a, h⟩ - ⟨a, h⟩ ^ p)).2 e
  rw [map_sub, map_pow, sub_eq_zero] at k
  obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 k.symm)
  exact ⟨z, (exists_residue_specialization nonarchimedean_sum_le_one_mul (⟨a, h⟩ - z)).1 (by rw [map_sub, map_intCast, hz, sub_self])⟩
theorem field_tower_derivation_property_of_uniformity (m : ℕ) {z : ℤ} (h : ν z < ν p ^ m) : ν z ≤ ν p ^ (m + 1) := by
  induction m generalizing z with
  | zero =>
    obtain ⟨z, rfl⟩ := dvd_of_common_eval_zero nonarchimedean_sum_le_one_mul hp h1 h
    simpa using mul_le_of_le_one_right (ν.nonneg p) (valuation_le_one_of_is_integral_int_1 nonarchimedean_sum_le_one_mul (isIntegral_algebraMap (x := z)))
  | succ m ih =>
    obtain ⟨z, rfl⟩ := dvd_of_common_eval_zero nonarchimedean_sum_le_one_mul hp h1 (h.trans_le (pow_le_one₀ (ν.nonneg _) h1.le))
    rw [Int.cast_mul, Int.cast_natCast, map_mul, pow_succ'] at h ⊢
    exact mul_le_mul_of_nonneg_left (ih (lt_of_mul_lt_mul_left h (ν.nonneg _))) (ν.nonneg _)
theorem period_jacobian_relation {r : ℕ} (h : ¬ p ∣ r) : ν r = 1 :=
  (valuation_le_one_of_is_integral_int_1 nonarchimedean_sum_le_one_mul (isIntegral_natCast r)).antisymm (not_lt.1 fun k => h (Int.natCast_dvd_natCast.1 (dvd_of_common_eval_zero nonarchimedean_sum_le_one_mul hp h1 (by simpa using k))))

theorem exists_rat_approx_aeval_of_unit_deriv [CharZero F] (fr : ∀ a, ν a ≤ 1 → ν (a - a ^ p) < 1) (θ : V nonarchimedean_sum_le_one_mul) (f : ℤ[X]) (pair_eq_code_of_equality : aeval θ f = 0)
    (f1 : ν (aeval θ f.derivative : V nonarchimedean_sum_le_one_mul) = 1) (g : ℚ[X]) : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, ν (aeval θ.1 g - q) < ε := by
  have p0 : ∀ m, 0 < ν p ^ m := fun m => pow_pos (ν.pos (Nat.cast_ne_zero.2 hp.ne_zero)) m
  have a : ∀ j : ℤ, ν (θ - j) < 1 → ν (θ - j) = ν (f.eval j : ℤ) := fun j h => by
    obtain ⟨k, e⟩ := (f.map (algebraMap ℤ (V nonarchimedean_sum_le_one_mul))).binomExpansion θ (j - θ)
    rw [add_sub_cancel, derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap, pair_eq_code_of_equality, zero_add,
      show (j : V nonarchimedean_sum_le_one_mul) = algebraMap ℤ _ j from rfl, aeval_algebraMap_apply_eq_algebraMap_eval, sq, ← mul_assoc, ← add_mul] at e
    have e' : ((f.eval j : ℤ) : F) = ((aeval θ f.derivative : V nonarchimedean_sum_le_one_mul) + k * (j - θ)) * (j - θ) := congrArg Subtype.val e
    rw [ν.map_sub] at h ⊢
    rw [e', map_mul, nonarchimedean_sum_le_one_mul.add_eq_left_of_lt ν.map_neg, f1, one_mul]
    rw [f1, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right k.2 (ν.nonneg _) h
  have b : ∀ m, ∃ j : ℤ, ν (θ - j) ≤ ν p ^ m := fun m => by
    induction m with
    | zero => exact ⟨0, by rw [Int.cast_zero, sub_zero]; exact θ.2⟩
    | succ m ih =>
      obtain ⟨j, hj⟩ := ih
      have l : ν ((θ - j) / p ^ m) ≤ 1 := by rwa [map_div₀, map_pow, div_le_one (p0 m)]
      obtain ⟨z, hz⟩ := mab_100 nonarchimedean_sum_le_one_mul hp h1 l (fr _ l)
      rw [div_sub' (pow_ne_zero m (Nat.cast_ne_zero.2 hp.ne_zero)), map_div₀, map_pow, div_lt_one (p0 m), sub_sub] at hz
      norm_cast at hz
      have := a _ (hz.trans_le (pow_le_one₀ (ν.nonneg _) h1.le))
      exact ⟨_, this.trans_le (field_tower_derivation_property_of_uniformity nonarchimedean_sum_le_one_mul hp h1 m (this ▸ hz))⟩
  induction g using Polynomial.induction_on with
  | C c => exact fun ε h => ⟨c, by simpa using h⟩
  | add g g' i i' =>
    intro ε h
    obtain ⟨q, k⟩ := i ε h
    obtain ⟨q', k'⟩ := i' ε h
    exact ⟨q + q', by rw [map_add, Rat.cast_add, add_sub_add_comm]; exact (nonarchimedean_sum_le_one_mul _ _).trans_lt (max_lt k k')⟩
  | monomial n c i =>
    intro ε h
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    generalize aeval θ.1 (C c * X ^ n) = u at i
    obtain ⟨q, k⟩ := i ε h
    have u0 := ν.nonneg u
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos h (by linarith : 0 < ν u + 1)) h1
    obtain ⟨j, hj⟩ := b m
    refine ⟨q * j, ?_⟩
    rw [show u * θ.1 - (q * j : ℚ) = u * (θ - j) + (u - q) * j by push_cast; ring]
    refine (nonarchimedean_sum_le_one_mul _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
    · nlinarith [(lt_div_iff₀ (by linarith)).1 (hj.trans_lt hm), ν.nonneg (θ - j)]
    · exact (mul_le_of_le_one_right (ν.nonneg _) (valuation_le_one_of_is_integral_int_1 nonarchimedean_sum_le_one_mul (isIntegral_algebraMap (x := j)))).trans_lt k
end

variable {K : Type} [Field K] [NumberField K] {H : ℝ}
theorem exists_primitive_residue_multiple {n : ℕ} (β : Fin n → 𝓞 K) (g : ∀ φ ψ : K →+* ℂ, (∀ i, φ (β i) = ψ (β i)) → φ = ψ) (h : ∀ (φ : K →+* ℂ) i, ‖φ (β i)‖ ≤ H) :
    ∃ θ : 𝓞 K, ℚ⟮(θ : K)⟯ = ⊤ ∧ ∀ φ : K →+* ℂ, ‖φ θ‖ ≤ n * ((finrank ℚ K * n + 1) ^ n * H) := by
  classical
  obtain ⟨φ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  let q := fun ψ : K →+* ℂ => ∑ i : Fin n, monomial i.1 (φ₀ (β i) - ψ (β i))
  obtain ⟨t, ht⟩ := not_forall.1 fun e => prod_ne_zero_iff.2 (fun ψ a z => (mem_erase.1 a).1 (g _ _ fun i => by
      have := congrArg (coeff · i.1) z
      simp only [q, finset_sum_coeff, coeff_monomial, Fin.val_inj, sum_ite_eq', mem_univ, if_true, coeff_zero] at this
      exact (sub_eq_zero.1 this).symm))
    (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∏ ψ ∈ univ.erase φ₀, q ψ) (f := fun t : Fin (finrank ℚ K * n + 1) => (t.1 : ℂ))
      (Nat.cast_injective.comp Fin.val_injective) e (by
        rw [Fintype.card_fin, ← Embeddings.card K ℂ]
        exact Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ n fun ψ _ => natDegree_sum_le_of_forall_le _ _
          fun i _ => (natDegree_monomial_le _).trans i.2.le).trans (Nat.mul_le_mul_right n (card_le_univ _))))))
  have e : ∀ φ : K →+* ℂ, φ ((∑ i, β i * (t.1 : 𝓞 K) ^ i.1 : 𝓞 K) : K) = ∑ i, φ (β i) * (t.1 : ℂ) ^ i.1 := fun φ => by simp
  refine ⟨∑ i, β i * (t.1 : 𝓞 K) ^ i.1, (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _) _
    φ₀.toRatAlgHom).2 fun ψ k => AlgHom.coe_ringHom_injective (by_contra fun c => ht ?_), fun φ => ?_⟩
  · rw [eval_prod]
    refine prod_eq_zero (mem_erase.2 ⟨Ne.symm c, mem_univ _⟩) ?_
    simpa only [q, eval_finset_sum, eval_monomial, sub_mul, sum_sub_distrib, sub_eq_zero] using (e φ₀).symm.trans (k.trans (e ψ))
  rw [e]
  refine (norm_sum_le_of_le _ (n := fun _ => (finrank ℚ K * n + 1) ^ n * H) fun i _ => ?_).trans_eq (by simp)
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
  have : (t.1 : ℝ) ≤ finrank ℚ K * n + 1 := by exact_mod_cast t.2.le
  exact mul_le_mul ((pow_le_pow_left₀ t.1.cast_nonneg this _).trans (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) i.2.le))
    (h φ i) (norm_nonneg _) (by positivity)

theorem norm_multiset_prod_le_pow_1 (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ ≤ H) : ‖s.prod‖ ≤ H ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact norm_mul_le_of_le (h a (Multiset.mem_cons_self _ _)) (ih fun b k => h b (Multiset.mem_cons_of_mem k))

theorem abs_val_form_le (θ : 𝓞 K) (g : ℚ⟮(θ : K)⟯ = ⊤) (H1 : 1 ≤ H) (h : ∀ φ : K →+* ℂ, ‖φ θ‖ ≤ H) : ∃ r : ℕ, 0 < r ∧
    (r : ℝ) ≤ ((2 * H) ^ finrank ℚ K) ^ finrank ℚ K ∧ (discr K).natAbs ∣ r ∧ aeval θ (minpoly ℤ θ).derivative ∣ r ∧
      ∀ a : K, ∃ g : ℚ[X], aeval (θ : K) g = a := by
  classical
  have i : IsIntegral ℚ (θ : K) := .of_finite _ _
  have g' : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic i.isAlgebraic, g, top_toSubalgebra]
  have e : ((aeval θ (minpoly ℤ θ).derivative : 𝓞 K) : K) = aeval (θ : K) (minpoly ℚ (θ : K)).derivative := by
    rw [show minpoly ℚ (θ : K) = _ from minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral, derivative_map, aeval_map_algebraMap]
    exact (aeval_algebraMap_apply K θ _).symm
  refine ⟨Ideal.absNorm (.span {aeval θ (minpoly ℤ θ).derivative}), Nat.pos_of_ne_zero fun z => ?_, ?_, absNorm_differentIdeal K (𝓞 K) ▸
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (aeval_derivative_mem_differentIdeal ℤ ℚ K θ g')),
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _), fun a => (Algebra.adjoin_singleton_eq_range_aeval ℚ (θ : K)).le (g'.ge trivial)⟩
  · rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at z
    exact (Algebra.IsSeparable.isSeparable ℚ (θ : K)).aeval_derivative_ne_zero (minpoly.aeval _ _) (by rw [← e, z]; rfl)
  have N := Algebra.norm_eq_prod_embeddings ℚ ℂ ((aeval θ (minpoly ℤ θ).derivative : 𝓞 K) : K)
  rw [← Algebra.coe_norm_int, map_intCast] at N
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, N, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun φ _ => ?_).trans_eq (by rw [prod_const, card_univ, AlgHom.card])
  have m := (minpoly.monic i).map (algebraMap ℚ ℂ)
  rw [e, ← aeval_algHom_apply, ← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m
    ((mem_roots m.ne_zero).2 (by rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]))]
  refine (norm_multiset_prod_le_pow_1 (H := 2 * H) _ fun a k => ?_).trans (pow_le_pow_right₀ (by linarith) ?_)
  · obtain ⟨a, k', rfl⟩ := Multiset.mem_map.1 k
    obtain ⟨ψ, rfl⟩ := (Embeddings.range_eval_eq_rootSet_minpoly K ℂ (θ : K)).ge
      (mem_coe.2 (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase k')))
    exact two_mul H ▸ norm_sub_le_of_le (h φ) (h ψ)
  · rw [Multiset.card_map]
    exact Multiset.card_erase_le.trans ((card_roots' _).trans (natDegree_map_le.trans (minpoly.natDegree_le _)))

theorem exists_exponential_counting_parameters {U Y : ℝ} {n D c : ℕ} (h : 2 ≤ U) (hD : D ≤ U) (pol_105 : 0 ≤ Y) (hY : Y ≤ (U + 2) ^ c) :
    Y + D * (D * (1 + (n + (n * (D * n) + (Y + Y))))) ≤ U ^ (n * n + n + 4 + (2 * c + 3)) := by
  have k : ((n * n + n + 4 : ℕ) : ℝ) ≤ U ^ (n * n + n + 4) :=
    (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ _).trans (by gcongr)
  have y : Y ≤ U ^ (2 * c) := hY.trans (by rw [pow_mul]; gcongr; nlinarith)
  have o : 1 ≤ U ^ (2 * c) := one_le_pow₀ (by linarith)
  rw [pow_add U _ (2 * c + 3), pow_add U (2 * c) 3]
  generalize U ^ (2 * c) = T at y o
  have u : T ≤ T * U := by nlinarith
  have u' : U ≤ T * U := by nlinarith
  have triple_sub_one_mul_eq_zero : T * U ≤ U * (U * (T * U)) := (le_mul_of_one_le_left (by linarith) (by linarith)).trans
    (le_mul_of_one_le_left (by positivity) (by linarith))
  calc _ ≤ U * (U * (T * U)) + U * (U * (T * U + (n * (T * U) + (n * (T * U * n) + (T * U + T * U))))) := by
        gcongr <;> nlinarith [n.cast_nonneg (α := ℝ)]
    _ = ((n * n + n + 4 : ℕ) : ℝ) * (T * U ^ 3) := by push_cast; ring
    _ ≤ _ := by gcongr

theorem height_bound_of_embedding_conjugacy (aut : ∀ (L : Type) [Field L] [NumberField L] (j τ : L →+* ℂ), ∃ s : ℂ ≃+* ℂ, ∀ y, s (j y) = τ y) {n c : ℕ}
    (k : IntermediateField ℚ ℂ) {X : ℝ} (b : Fin n → ℂ) (s : ℕ) (fd : FiniteDimensional ℚ k) (hX : 2 ≤ X) (hb : ∀ i, b i ∈ k) (s0 : 0 < s)
    (s1 : Real.log s ≤ (finrank ℚ k + X + 2) ^ c)
    (s2 : ∀ i, IsIntegral ℤ (s * b i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (b i)‖ ≤ Real.exp ((finrank ℚ k + X + 2) ^ c)) :
    ∃ (r : ℕ) (_ : NumberField (adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (finrank ℚ k + X) ^ (n * n + n + 4 + (2 * c + 3)) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr (adjoin ℚ (Set.range b)) → q ∣ r) ∧
      ∀ (p : ℕ) (ν : AbsoluteValue ℂ ℝ) (σ : ℂ ≃+* ℂ), IsNonarchimedean ν → p.Prime → ν p < 1 → (∀ a, ν a ≤ 1 → ν (σ a - a ^ p) < 1) →
        ¬ p ∣ r → (∀ i, ν (b i) ≤ 1) ∧ ((∀ i, σ (b i) = b i) → ∀ a ∈ adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, ν (a - q) < ε) := by
  have l : adjoin ℚ (Set.range b) ≤ k := adjoin_le_iff.2 (Set.range_subset_iff.2 hb)
  have exists_extension_matrix_data : NumberField (adjoin ℚ (Set.range b)) :=
    { to_finiteDimensional := FiniteDimensional.of_injective (inclusion l).toLinearMap (inclusion l).injective }
  have dl : (finrank ℚ (adjoin ℚ (Set.range b)) : ℝ) ≤ finrank ℚ k :=
    Nat.cast_le.2 (LinearMap.finrank_le_finrank_of_injective (f := (inclusion l).toLinearMap) (inclusion l).injective)
  let j := algebraMap (adjoin ℚ (Set.range b)) ℂ
  let b' := fun i => (⟨b i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range b))
  have g : ∀ φ ψ : adjoin ℚ (Set.range b) →+* ℂ, (∀ i, φ (b' i) = ψ (b' i)) → φ = ψ := fun φ ψ e =>
    RingHom.ext (AlgHom.congr_fun (adjoin_algHom_ext ℚ (φ₁ := φ.toRatAlgHom) (φ₂ := ψ.toRatAlgHom) (by rintro _ ⟨i, rfl⟩; exact e i)))
  have pol_105 : (0 : ℝ) ≤ (finrank ℚ k + X + 2) ^ c := by positivity
  have N := exists_exponential_counting_parameters (n := n) (by linarith [(finrank ℚ k).cast_nonneg (α := ℝ)] : 2 ≤ finrank ℚ k + X) (dl.trans (by linarith)) pol_105 le_rfl
  generalize (finrank ℚ k + X + 2 : ℝ) ^ c = Y at s1 s2 pol_105 N
  have mul_vec_eq_zero_of_det_ne_zero : (0 : ℝ) < s := Nat.cast_pos.2 s0
  obtain ⟨θ, t1, t2⟩ := exists_primitive_residue_multiple (H := Y.exp * Y.exp) (fun i => ⟨s * b' i, (isIntegral_algebraMap_iff (B := ℂ)).1 (s2 i).1⟩)
    (fun φ ψ e => g φ ψ fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 s0.ne' : (s : ℂ) ≠ 0) (by
      simpa only [map_mul, map_natCast] using (show φ (s * b' i) = ψ (s * b' i) from e i))) fun φ i => by
      obtain ⟨σ, e⟩ := aut _ j φ
      show ‖φ (s * b' i)‖ ≤ _
      rw [map_mul, map_natCast, ← e]
      exact norm_mul_le_of_le (by rw [Complex.norm_natCast]; exact (Real.log_le_iff_le_exp mul_vec_eq_zero_of_det_ne_zero).1 s1) ((s2 i).2 σ)
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2, ⟨w, add_le_mul_add_div⟩, mul_pow_add_sq_le⟩ := abs_val_form_le (H := Real.exp (n + (n * (finrank ℚ (adjoin ℚ (Set.range b)) * n) + (Y + Y)))) θ t1
    (Real.one_le_exp (by positivity)) fun φ => (t2 φ).trans (by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [by linarith [Real.add_one_le_exp (n : ℝ)], Real.add_one_le_exp _])
  have polynomial_comparison : (0 : ℝ) < r := Nat.cast_pos.2 tendsto_inv_pow_at_top_zero
  refine ⟨s * r, exists_extension_matrix_data, mul_pos s0 tendsto_inv_pow_at_top_zero, ?_, fun q _ h => ((Int.natCast_dvd.1 h).trans r2).mul_left s, fun p ν σ nonarchimedean_sum_le_one_mul hp h1 fr h => ⟨fun i => ?_, fun fx a ha => ?_⟩⟩
  · rw [Nat.cast_mul, Real.log_mul mul_vec_eq_zero_of_det_ne_zero.ne' polynomial_comparison.ne']
    refine (add_le_add s1 ((Real.log_le_iff_le_exp polynomial_comparison).2 (r1.trans ?_))).trans N
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add 1]
    gcongr
    linarith [Real.add_one_le_exp (1 : ℝ)]
  · simpa [period_jacobian_relation nonarchimedean_sum_le_one_mul hp h1 fun k => h (k.mul_right r)] using valuation_le_one_of_is_integral_int_1 nonarchimedean_sum_le_one_mul (s2 i).1
  have na' : IsNonarchimedean (ν.comp j.injective) := fun x y => nonarchimedean_sum_le_one_mul x.1 y.1
  let u : 𝓞 (adjoin ℚ (Set.range b)) →+* V na' := (algebraMap _ _).codRestrict _ fun x => valuation_le_one_of_is_integral_int_1 na' x.isIntegral_coe
  have valuation_eq_of_uniformization := aeval_algHom_apply u.toIntAlgHom θ
  obtain ⟨G, e⟩ := mul_pow_add_sq_le ⟨a, ha⟩
  intro ε ε0
  obtain ⟨q, hq⟩ := exists_rat_approx_aeval_of_unit_deriv na' hp h1 (fun x m => by
    have := fr x m
    rwa [show σ x = x from DFunLike.congr_fun (g (σ.toRingHom.comp j) j fx) x] at this) (u θ) (minpoly ℤ θ)
    ((valuation_eq_of_uniformization _).trans (by rw [minpoly.aeval, map_zero])) (by
      have o := period_jacobian_relation na' hp h1 fun k => h (k.mul_left s)
      rw [← map_natCast (algebraMap (𝓞 (adjoin ℚ (Set.range b))) _), add_le_mul_add_div, map_mul, map_mul] at o
      rw [show aeval (u θ) _ = _ from valuation_eq_of_uniformization _]
      exact le_antisymm (u _).2 (o.ge.trans (mul_le_of_le_one_right (ν.nonneg _) (u w).2))) G ε ε0
  rw [show aeval (u θ).1 G = _ from e] at hq
  exact ⟨q, hq⟩
end finite_scale_index.PadicLieComparison.satisfies_local_ideal_condition
