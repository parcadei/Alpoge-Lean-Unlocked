module

public import P.CompactChartDensityGluing_M69642
public import P.ImageTopEqPower_M50779
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.SumLogBlockBoundsLe_M52947
public import P.MatrixActionMemOfMapsLe_M07785
public import P.IndexedSubspaceOfMultisetLe_M70640
public import P.MappedRelationEqBase_M45229

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions.CoprimeLifting

theorem exists_local_degree_weights {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hoff : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons) :
    ∃ c : Fin k → ℝ,
      (∀ v, (E.R v : ℝ) * (E.model_at_level e).exi_111 - (E.model_at_level e).matrix_action_weight (E.g v) (E.z v) (E.R v) ≤ c v) ∧
      (∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.local_matrix_error ℓ (binary_monomial_row p e) (E.map_111 e)) ∧
      ∑ v, Real.log |(E.u v p : ℝ)| * c v ≤ A.local_component_lifting (binary_monomial_row p e) (E.map_111 e) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', e = d' + 1 := ⟨e - 1, by omega⟩
  set D := E.toData_1 with hD
  set F : Multiset (Fin k) → A.M.Sub (Fin (d' + 1)) := fun m => com_125.multiset_indexed_subspace D (d' + 1) m (d' + 1) with hF
  set rep : Fin k → Multiset (Fin k) := fun w => Multiset.replicate (2 * D.R w) w with hrep
  set pre : ℕ → Multiset (Fin k) := fun n =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n), rep w with hpre
  set c : Fin k → ℝ := fun v => Fin_101.eta_100 (F (pre v + rep v)) - Fin_101.eta_100 (F (pre v)) with hc
  have h_mem_1268 : ∀ v : Fin k, Finset.univ.filter (fun w : Fin k => (w : ℕ) < (v : ℕ) + 1) =
      insert v (Finset.univ.filter (fun w : Fin k => (w : ℕ) < v)) := by
    intro v
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · omega
      · omega
  have hnot : ∀ v : Fin k, v ∉ Finset.univ.filter (fun w : Fin k => (w : ℕ) < v) := by
    intro v
    simp
  have h_loc_23961 : ∀ v : Fin k, pre ((v : ℕ) + 1) = pre v + rep v := by
    intro v
    simp only [hpre]
    rw [h_mem_1268 v, Finset.sum_insert (hnot v), add_comm]
  have szp_100 : pre k = com_125.index_multiset D := by
    simp only [hpre]
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt)]
    rw [Finset.sum_eq_multiset_sum]
    rfl
  have hsub : ∀ v : Fin k, pre v + rep v ≤ com_125.index_multiset D := by
    intro v
    rw [← h_loc_23961 v, ← szp_100]
    simp only [hpre]
    exact Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega)
  have hei_109 : ∀ v, (E.R v : ℝ) * (E.model_at_level (d' + 1)).exi_111 - (E.model_at_level (d' + 1)).matrix_action_weight (E.g v) (E.z v) (E.R v) ≤ c v :=
    fun v => index_multiset_weight_bound E he₁ he v (pre v) (hsub v)
  have hchain : ∀ ℓ : Nat.Primes, ∀ n : ℕ, E.map_111 (d' + 1) ≤ F (pre n) ∧
      ENNReal.ofReal (∑ v ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n),
          (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ (F (pre n))).map (binary_monomial_row p (d' + 1)))
          ((A.disjoint_average_norm_dist_bounds ℓ (E.map_111 (d' + 1))).map (binary_monomial_row p (d' + 1))) := by
    intro ℓ n
    induction n with
    | zero =>
      have h0 : pre 0 = 0 := by simp [hpre]
      have hF0 : F (pre 0) = E.map_111 (d' + 1) := by
        rw [h0]
        exact com_125.multiset_indexed_subspace_zero D (d' + 1)
      refine ⟨hF0.ge, ?_⟩
      have hemp : Finset.univ.filter (fun w : Fin k => (w : ℕ) < 0) = ∅ := by
        ext w
        simp
      rw [hemp, Finset.sum_empty, ENNReal.ofReal_zero]
      exact zero_le
    | succ n ih =>
      obtain ⟨hle, hrel⟩ := ih
      by_cases hn : n < k
      · set v : Fin k := ⟨n, hn⟩ with wed_100
        have h_loc_21870 : (v : ℕ) = n := rfl
        have hps := h_loc_23961 v
        rw [h_loc_21870] at hps
        have pairing_sub_left := h_mem_1268 v
        rw [h_loc_21870] at pairing_sub_left
        obtain ⟨h_loc_11788, h_arg_3498⟩ := multiset_subspace_succ E hp hoff ℓ d' v (pre n) (2 * D.R v)
        refine ⟨?_, ?_⟩
        · rw [hps]; exact hle.trans h_loc_11788
        · rw [pairing_sub_left, Finset.sum_insert (by rw [← h_loc_21870]; exact hnot v), hps]
          rw [mapped_relation_eq_base ℓ (binary_monomial_row p (d' + 1)) hle h_loc_11788]
          have h_le_1258 : c v = Fin_101.eta_100 (F (pre n + rep v)) - Fin_101.eta_100 (F (pre n)) := by
            simp only [hc, h_loc_21870]
          rw [h_le_1258]
          refine ENNReal.ofReal_add_le.trans (add_le_add h_arg_3498 hrel)
      · have pairing_sub_left : Finset.univ.filter (fun w : Fin k => (w : ℕ) < n + 1) =
            Finset.univ.filter (fun w : Fin k => (w : ℕ) < n) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro _ <;> omega
        have hps : pre (n + 1) = pre n := by simp only [hpre]; rw [pairing_sub_left]
        rw [pairing_sub_left, hps]
        exact ⟨hle, hrel⟩
  have hc0 : ∀ v, 0 ≤ c v := by
    intro v
    obtain ⟨h_loc_11788, -⟩ := multiset_subspace_succ E hp hoff ⟨2, Nat.prime_two⟩ d' v (pre v) (2 * D.R v)
    have := Fin_101.ratio_multiplier_mono h_loc_11788
    simp only [hc]
    linarith
  have hτ : ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
      A.local_matrix_error ℓ (binary_monomial_row p (d' + 1)) (E.map_111 (d' + 1)) := by
    intro ℓ
    obtain ⟨-, hrel⟩ := hchain ℓ k
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt), szp_100] at hrel
    have hF' : F (com_125.index_multiset D) = E.map_product_le_add_degree_1 (d' + 1) (d' + 1) :=
      com_125.index_multiset_subspace_eq D (by omega)
    rw [hF'] at hrel
    refine hrel.trans ?_
    unfold DenseRationalPlaceSystem.local_matrix_error
    apply RelativeSubmoduleMeasure.rel_monotone_left (A.pl ℓ).T.toRelativeSubmoduleMeasure
    calc (A.disjoint_average_norm_dist_bounds ℓ (E.map_product_le_add_degree_1 (d' + 1) (d' + 1))).map (binary_monomial_row p (d' + 1))
        ≤ A.disjoint_average_norm_dist_bounds ℓ ((E.map_product_le_add_degree_1 (d' + 1) (d' + 1)).map (cast_int_matrix ℚ (binary_monomial_row p (d' + 1)))) := A.local_subspace_map ℓ _ _
      _ = A.disjoint_average_norm_dist_bounds ℓ ((E.map_111 (d' + 1)).map (cast_int_matrix ℚ (binary_monomial_row p (d' + 1)))) := by
        rw [PrimeMatrixConstructions.cast_binary_monomial_row, ← E.fiber_eq_map_binary_monomial_1 (d' + 1) hoff.1, E.fiber_eq_map_binary_monomial (d' + 1) hoff]
  refine ⟨c, hei_109, hτ, ?_⟩
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (PrimeMatrixConstructions.finite_common_prime_divisors (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hoff v)).toFinset with hs
  have hw : A.GeneratedSublattice (E.map_111 (d' + 1)) := DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin (d' + 1)
  have hfin : ∀ ℓ : Nat.Primes, A.local_matrix_error ℓ (binary_monomial_row p (d' + 1)) (E.map_111 (d' + 1)) ≠ ⊤ :=
    fun ℓ => DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v ≤
      A.prime_subspace_weight ℓ (binary_monomial_row p (d' + 1)) (E.map_111 (d' + 1)) := fun ℓ => by
    rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have exh_100 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log |(E.u v p : ℝ)| =
      ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
    intro v
    rw [PrimeMatrixConstructions.sum_log_mul_factorization_eq_log (s := s) (u := E.u v p) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
  have hsum := summable_log_prime_matrix_measure (A := A) (t := binary_monomial_row p (d' + 1)) (S := E.map_111 (d' + 1)) (d.summable _ _ hw)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * A.prime_subspace_weight ℓ (binary_monomial_row p (d' + 1)) (E.map_111 (d' + 1)) := fun ℓ =>
    mul_nonneg (exh_100 ℓ) (by rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]; exact ENNReal.toReal_nonneg)
  calc ∑ v, Real.log |(E.u v p : ℝ)| * c v
      = ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [h2 v, mul_comm]
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (binary_monomial_row p (d' + 1)) (E.map_111 (d' + 1)) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (exh_100 ℓ)
    _ ≤ A.local_component_lifting (binary_monomial_row p (d' + 1)) (E.map_111 (d' + 1)) := by
        unfold DenseRationalPlaceSystem.local_component_lifting
        exact hsum.sum_le_tsum s (fun ℓ _ => hnn ℓ)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
