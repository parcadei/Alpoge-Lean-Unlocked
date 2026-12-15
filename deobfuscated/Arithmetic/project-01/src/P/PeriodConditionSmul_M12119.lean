import P.FieldRangeNormalize_M66174
import P.TorsionDifferenceAnnihilated_M64260

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.field_bound_of_weighted_order

open ComplexArithmetic.K is_dependent_over_set Eff_100 ComplexTorusAction

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem period_condition_smul {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (auxiliary_index_type (Fin g))} {q : ℕ}
    {F : V (Fin g) → ℂ} (h : period_function_condition_1 Ω Λ q F) (c : ℂ) : period_function_condition_1 Ω Λ q (c • F) :=
  ⟨h.1.smul c, fun l hl => funext fun x => by
    have := congrFun (h.2 l hl) x
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [mul_left_comm, this]⟩

theorem theta_reduction_of_prime_ideal (red : sub_mem_of_theta_proportionality) {X : ComplexTorusAction g k Γ} {N : ℕ} (N₀ : N ≠ 0)
    (four : 4 ∣ N) (form : ∀ b, period_function_condition_1 X.Ω X.lattice (N ^ 2) (theta_series_summand N X.Ω b)) {p : ℕ}
    [Fact p.Prime] (p₂ : p ≠ 2) {e : Alg_100 →+* ℂ} {ι : Alg_100 →+* PadicAlgCl p} {σ : Γ} {γ : RingAut Alg_100}
    (hσ : ∀ z, σ.1 (e z) = e (γ z)) (hγ : padic_automorphism_condition ι 1 γ) {y : FiniteRelationWitnesses (Fin g) 8 → Alg_100}
    (hy : is_etale_polynomial_presentation e y (theta_coefficient 8 X.Ω)) (norm_kronecker_eq_mul : padic_embedding_condition_1 ι y) (the_104 : X.weighted_witt_matrix_condition σ (theta_series_summand N X.Ω)) :
    X.prime_action_condition σ p := by
  obtain ⟨c, hc⟩ := four
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => N₀ (by rw [hc, h, mul_zero])
  have h4 : c * 4 = N := by rw [hc, mul_comm]
  obtain ⟨d, -, hd⟩ := the_104
  intro n P hn hP
  refine torsion_difference_annihilated (fun m m₀ P => exists_smul_eq_quotient _ m₀ P) (X.action σ) Fact.out (l := k * c)
    (mul_ne_zero X.ne_zero c₀.ne') (fun m Q hm hQ => ?_) n P hn hP
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective Q
  have m₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have ht : m • t ∈ X.lattice := (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hQ)
  obtain ⟨t', mv⟩ := X.exists_finite_congruence_representatives_1 σ (n := 2 * m) (by positivity) t
  have act : X.action σ (t : auxiliary_index_type (Fin g) ⧸ X.lattice) = t' := by
    have h₁ := TranslatedFrame.integral_condition_of_dvd (by positivity) (one_dvd _) mv
    rwa [TranslatedFrame, Nat.cast_one, inv_one, one_smul, one_smul] at h₁
  have ht' : m • t' ∈ X.lattice := mv.nsmul_mem_of_mem_kernel (by positivity) ht
  have val (b) : σ.1 (theta_series_summand N X.Ω b (chain_of_injective_reindexing t)) = d * theta_series_summand N X.Ω b (chain_of_injective_reindexing t') := by
    simpa using action_apply_reindexed (period_condition_smul (form b) d) (hd b) m₀ ht mv
  have rel : σ.1 ∘ (theta_series_summand 4 X.Ω · (chain_of_injective_reindexing (c • t))) = d • (theta_series_summand 4 X.Ω · (chain_of_injective_reindexing (c • t'))) := by
    funext b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, reindex_nsmul_1, theta_summand_smul c₀ h4]
    exact val _
  have mem : c • t - c • t' ∈ NondegenerateAdjointRepresentation (Fin g) := red g p X.Ω e ι y σ.1 γ (c • t) (c • t') m d X.exi_130 p₂ hy norm_kronecker_eq_mul
    hσ hγ hm (by rw [← smul_sub, smul_comm, smul_sub m t t']; exact nsmul_mem (X.le (sub_mem ht ht')) c) rel
  have z := (QuotientAddGroup.eq_zero_iff _).2 (X.exponent _ mem)
  rw [act, ← neg_eq_zero, ← z]
  simp only [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, mul_smul, neg_sub]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.field_bound_of_weighted_order
