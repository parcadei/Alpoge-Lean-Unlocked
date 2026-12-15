import P.PairedBoundOfEightDvd_M46926
import P.ExistsUpperTriangularFactor_M27885
import P.ExistsLocalUniformCrt_M81176

namespace NumberFieldEmbeddings_1

open IdealMatrices int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap

theorem coprime_annihilators_force_zero {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G} (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem fixed_on_two_primary_torsion {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, wed_100⟩ := ControlledLocalParameters.geometric_sum_two_adic_factorization (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := wed_100 S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero, neg_zero]

theorem exists_pow_fixing_finset (γ : RingAut Alg_100) (Z : Finset Alg_100) : ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : Alg_100 => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite Alg_100)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : Equ_100} [NumberField K] [NumberField L] [NumberField M] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ TranslatedThresholdFamily A} [Fact p.Prime] {ι : Alg_100 →+* PadicAlgCl p}

omit [NumberField K] in
theorem torsion_difference_annihilated {γ : compatible_group_actions K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : TranslatedThresholdFamily A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ) (P : TranslatedThresholdFamily A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P := (is_dependent_over_set.encard_ge_of_short_vector K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (coprime_annihilators_force_zero ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem period_matrix_compatibility_bound {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : PeriodIsogenyData (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : compatible_group_actions L, AffineLieMorphism ε π φ (int_106.exists_residue_specialization le γ)) : ∃ Y : Ab L e ε (Fin n), ∀ γ : compatible_group_actions L,
      ((∀ (j : ℕ) (P : TranslatedThresholdFamily A), 2 ^ j • P = 0 → int_106.exists_residue_specialization le γ • P = P) → ∀ j, group_condition_of_coprime Y.Φ γ (2 ^ j)) ∧
        ∀ a : auxiliary_index_type (Fin n), ∃ a' : auxiliary_index_type (Fin n), Y.Φ γ a = a' ∧ ∀ i, int_106.exists_residue_specialization le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, law⟩ := z.exists_computable_theta_level
  let w : compatible_group_actions L →* AddMonoid.End (PairedCoreHypotheses.TranslatedThresholdFamily A) :=
    (DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily A)).comp (int_106.exists_residue_specialization le)
  let ρ : ι → auxiliary_index_type (Fin n) →+ PairedCoreHypotheses.TranslatedThresholdFamily A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, is_compatible_lie_extension, hN⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨U, -, u⟩ := law _ (f γ) N is_compatible_lie_extension
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin n) := z.low
  have up : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin n), ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := exists_equivariant_lift_preserving_subgroup w ρ (is_dependent_over_set.NondegenerateAdjointRepresentation (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, exists_monic_division_degree_bound⟩ := DualLieFrames.T.UnivariateReduction.weighted_sum_on_count_fibre (r := 2) l z.iso.ne
  have fx : ∀ γ : compatible_group_actions L, (∀ (j : ℕ) (P : PairedCoreHypotheses.TranslatedThresholdFamily A), 2 ^ j • P = 0 → int_106.exists_residue_specialization le γ • P = P) →
      ∀ j, group_condition_of_coprime Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_odd_and_two_pow_torsion (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := exists_monic_division_degree_bound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have measure_estimate_of_continuous_graph : TorsionActionCompatibility ε θ Φ := by
    refine action_trivial_on_two_power_torsion dyadic_quadratic_valuation_bound ⟨fun γ N is_compatible_lie_extension => ?_, fun N is_compatible_lie_extension => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N is_compatible_lie_extension
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : FiniteRelationWitnesses (Fin n) N × ι => finite_place_sum.ThetaLevelHypotheses.exists_finite_pointwise_stabilizer_witness (ρ x.2 (exists_coordinate_slice_degree_lt_three x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := is_dependent_over_set.PolynomialSystems.exists_relation_mod_adjoint is_compatible_lie_extension hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (int_106.exists_residue_specialization le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.definable_vector_combination.derivation_of_leibniz_1.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, measure_estimate_of_continuous_graph, dyadic_quadratic_valuation_bound⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem fixes_prime_to_p_torsion_1 (b : TorsionUniformization_1 A X π) (t : p ≠ 2)
    (h : ∀ γ : compatible_group_actions K, padic_automorphism_condition ι 1 γ.1 → ∀ (j : ℕ) (P : TranslatedThresholdFamily A), 2 ^ j • P = 0 → γ • P = P) {γ : compatible_group_actions K}
    (f : padic_automorphism_condition ι 1 γ.1) : ∀ (N : ℕ) (P : TranslatedThresholdFamily A), ¬ p ∣ N → N • P = 0 → γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ := exists_upper_triangular_factor (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have bounded_field_representation_one : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.dyadic_quadratic_valuation_bound.ex, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, h_loc_20612⟩ := exi_133 (K := K) (by norm_num) bounded_field_representation_one
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector A (by norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, h_loc_16716⟩ := torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (TranslatedThresholdFamily A)).comp (int_106.exists_residue_specialization le₁)) fin le_rfl
    ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  obtain ⟨Y, hY⟩ := period_matrix_compatibility_bound z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(h_loc_16716 (int_106.exists_residue_specialization le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : TaggedMatrixPreservation (Int_102.pol_102 (ι.comp (algebraMap K Alg_100))) := ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := h_loc_20612 γ (double_block_equiv.fixes_root_of_unity E (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.sub_is_relative_derivation_iff _).1 d))))) f bounded_field_representation_one)
  have h₂ := (h_loc_16716 ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : compatible_group_actions K₂) (i : padic_automorphism_condition ι 1 τ.1) := (hY τ).1 (h (int_106.exists_residue_specialization (le₁.trans le₂) τ) i)
  refine torsion_difference_annihilated z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ := b.exists_theta_mem_mul_with_smul_identity P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.exists_theta_mem_mul_with_smul_identity fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (quotient_action_bound_of_not_dvd Y t (by decide) dvd_rfl
    (theta_residue_prime_condition Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem translated_threshold_of_padic_automorphism (b : TorsionUniformization_1 A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_arg_11392 : 8 ∣ r) :
    (∀ γ : compatible_group_actions K, padic_automorphism_condition ι 1 γ.1 → ∀ (N : ℕ) (P : TranslatedThresholdFamily A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : compatible_group_actions K, padic_automorphism_condition ι 1 γ.1 → ∀ P : TranslatedThresholdFamily A, 4 • P = 0 → γ • P = P) ∧
        finite_place_sum.K.PairedRepresentationBounds ι fun c : FiniteRelationWitnesses (Fin g) r => X.θ (exists_coordinate_slice_degree_lt_three c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j := fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2), theta_residue_prime_condition X t r₀ h_arg_11392 fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => fixes_prime_to_p_torsion_1 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_annihilators_force_zero ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.exists_independent_descent τ (int_106.exists_residue_specialization b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (int_106.exists_residue_specialization b.le τ) f (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.measure_estimate_of_continuous_graph.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := exists_pow_fixing_finset γ.1 (S ∪ Finset.univ.image fun i => (β i : Alg_100))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : padic_automorphism_condition ι 1 (γ ^ k).1 := by simpa only [one_pow] using padic_automorphism_condition_pow f k
  refine fixed_on_two_primary_torsion (fun n z => (is_dependent_over_set.encard_ge_of_short_vector K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine torsion_difference_annihilated m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.exists_theta_mem_mul_with_smul_identity (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.exists_theta_mem_mul_with_smul_identity P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.exists_independent_descent ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (quotient_action_bound_of_not_dvd X t r₀ h_arg_11392 u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end NumberFieldEmbeddings_1
