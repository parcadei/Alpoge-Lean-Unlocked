import P.ExistsEquivariantPeriodAction_M47078
import P.Core_M13217

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem ComplexTorusAction.torus_approximation_of_linear_maps (X : ComplexTorusAction g k Γ) {W : Matrix (Fin h) (Fin h) ℂ} (hW : Adj_101 W) {ι : Type} [Fintype ι]
    {φ : ι → auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin g)} (linear : ∀ i, ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      eve_101 X.Ω (chain_of_injective_reindexing (φ i a)) = N *ᵥ eve_101 W (chain_of_injective_reindexing a)) (isometry : ∀ a b, ∑ i, auxiliary_polynomial_substitution_1 (φ i a) (φ i b) = auxiliary_polynomial_substitution_1 a b)
    {L : AddSubgroup (auxiliary_index_type (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i, l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (auxiliary_index_type (Fin h) ⧸ L)} (h_loc_23683 : ∀ a a' : auxiliary_index_type (Fin h), u a = a' → ∀ i,
      X.action σ (l • φ i a : auxiliary_index_type (Fin g)) = (l • φ i a' : auxiliary_index_type (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', TranslatedFrame u n a a' → TranslatedFrame u n b b' → σ.1 (ex (auxiliary_polynomial_substitution_1 a b : ℚ)) = ex (auxiliary_polynomial_substitution_1 a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', period_function_condition_1 W L (r ^ 2) F ∧ period_function_condition_1 W L (r ^ 2) F' ∧ galois_period_compatibility σ.1 u F F' := by
  have power (f : ι → ℂ) : ex (∑ i, f i) = ∏ i, ex (f i) := by
    rw [ex, Finset.mul_sum, Complex.exp_sum]
    rfl
  have mat_109 (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : TranslatedFrame u ((∏ i, n i) * l) a a') (i) :
      TranslatedFrame (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine TranslatedFrame.integral_condition_of_dvd z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul, _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [TranslatedFrame, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, h_loc_23683 _ _ m, QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using mat_109 n n₀ 1 ha i) (by simpa using mat_109 n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (eq_zero_of_vanishes_on_chain X.exi_130 hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice := (IntegralPolynomials_4.exists_local_integral_of_valuation_mem t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.exists_finite_congruence_representatives_1 σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := TranslatedFrame.integral_condition_of_dvd (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [TranslatedFrame, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => exists_continuous_linear_extension ((m * l) • φ i)
  choose A hA using linear
  have s (x y) : ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y :=
    dense_range_reindexing.induction_on₂ (p := fun x y => ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
        simp only [hT, substitution_reindex]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [auxiliary_substitution_eq_1, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : period_function_condition_1 X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      period_function_condition_1 W L ((r * (m * l)) ^ 2) fun a => ∏ i, trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing x) G (T i a) := by
    have small := period_function_condition_1.base_estimate_of_norm_transform (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.exi_130
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := PolynomialSystems.auxiliary_substitution_mem (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, auxiliary_substitution_eq_1, nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨DifferentiablePointGerm.witt_filtration_finset_prod hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.exi_130) (fun _ => small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => dense_range_reindexing.induction_on (p := fun x => eve_101 X.Ω (T i x) =
        ((m * l) • A i) *ᵥ eve_101 W x) x (isClosed_eq (by unfold eve_101 complex_of_rooted_direction_system; fun_prop) (by unfold eve_101 complex_of_rooted_direction_system; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' chain_of_injective_reindexing reindex_add_1) _ _)
    rw [trdeg_of_independent_coordinate_polynomials, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0, Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (ex_ne_zero_2 _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm', fun a => ?_⟩
  choose n n₀ hn using fun i => galois_period_height_transfer hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha => ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (mat_109 n n₀ _ ha i)

end NumberFieldEmbeddings_1
