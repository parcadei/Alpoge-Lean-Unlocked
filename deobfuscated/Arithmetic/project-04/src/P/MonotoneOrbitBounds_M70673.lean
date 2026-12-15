import P.RankedValueSpace_M16746
import P.ExistsMapOfAevalEqZeroIff_M66159
import P.ContDiffAtSmulFderivApply_M99259

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationBasis.Y
open MvPolynomial Filter
open DynamicalSetting_1 (base_field)
open IntegralPolynomialRelations_3 (RelativelyClosedPullbackField U ideal_degree_condition ZeroFreePolydisc)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open Fintype (card)

variable {ι K : Type} [Fintype ι] [Field K] [Algebra base_field K]
abbrev MapComplexityBound (ι : Type) := MvPolynomial ι base_field

def MonotoneOrbitBounds (G : ℕ → ℕ) (c k : ℕ) : ℕ := (U 30 ∘ G)^[k] c

theorem monotone_orbit_bounds_succ (G : ℕ → ℕ) (c k : ℕ) : MonotoneOrbitBounds G c (k + 1) = U 30 (G (MonotoneOrbitBounds G c k)) := Function.iterate_succ_apply' _ _ _

def padic_matrix_polynomial_condition (g : ℕ) (t : ι → K) : Set (MapComplexityBound ι) := {P | ZeroFreePolydisc g P ∧ aeval t P = 0}

theorem mem_cone_ideal_iff_1 {g : ℕ} {t : ι → K} {P : MapComplexityBound ι} : P ∈ padic_matrix_polynomial_condition g t ↔ ZeroFreePolydisc g P ∧ aeval t P = 0 := Iff.rfl

theorem mem_annihilator_iff_aeval_eq_zero {t : ι → K} {P : MapComplexityBound ι} : P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field t ↔ aeval t P = 0 := RingHom.mem_ker

theorem evaluation_ideal_is_prime (t : ι → K) : (eval_eq_zero_of_mapped_theta_vanishing base_field t).IsPrime := RingHom.ker_isPrime _

theorem prime_height_le_card_variables (p : Ideal (MapComplexityBound ι)) [p.IsPrime] : p.height ≤ (card ι : ℕ∞) := by
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h
  first
  | exact_mod_cast h
  | exact WithBot.coe_le_coe.mp h

theorem exists_prime_over_annihilator (h_arg_10645 : IntegralPolynomialRelations_3.number_field_place_condition_2) {G : ℕ → ℕ} (hG : ∀ n, n ≤ G n) {t : ι → K} {m : ℕ} (hm : card ι ≤ m) {I : Ideal (MapComplexityBound ι)}
    (hI : ideal_degree_condition (G m) I) (ht : I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field t) :
    ∃ q : Ideal (MapComplexityBound ι), q.IsPrime ∧ I ≤ q ∧ ideal_degree_condition (U 30 (G m)) q ∧ q ≤ eval_eq_zero_of_mapped_theta_vanishing base_field t := by
  haveI := evaluation_ideal_is_prime t
  obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le ht
  have hc : card ι + card Empty ≤ G m := by rw [Fintype.card_empty, add_zero]; exact hm.trans (hG m)
  exact ⟨q, hq.1.1, hq.1.2, ((h_arg_10645 K ι Empty (G m) hc).2.1 I hI q hq).mono (IntegralPolynomialRelations_3.root_submonoid_le (by omega) le_rfl), hqt⟩

theorem exists_injective_aeval_in_adjoin (h_arg_10645 : IntegralPolynomialRelations_3.number_field_place_condition_2) : UniformPoints_1.Y.subst_hom_valuation_extension := by
  intro K ι _ _ _ _ _ G h_measurable_43 hG t
  have : Countable base_field := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ base_field).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have h_le_2560 : ∀ k, card ι ≤ MonotoneOrbitBounds G (card ι) k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [monotone_orbit_bounds_succ]; exact ih.trans ((hG _).trans (IntegralPolynomialRelations_3.le_upper_bound _ _))
  have exists_residue_derivation_bounds : ∀ k : ℕ, (∃ n ≤ MonotoneOrbitBounds G (card ι) k, ∃ ξ : ι → K, RelativelyClosedPullbackField n ξ ∧ IntegralPolynomialRelations_3.BoundedCentralizerWitness (G n) (eval_eq_zero_of_mapped_theta_vanishing base_field ξ) t) ∨
      ∃ p : Ideal (MapComplexityBound ι), p.IsPrime ∧ ideal_degree_condition (MonotoneOrbitBounds G (card ι) (k + 1)) p ∧ p ≤ eval_eq_zero_of_mapped_theta_vanishing base_field t ∧ ((k : ℕ) : ℕ∞) ≤ p.height := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨q, hq, -, h_mem_1049, hqt⟩ := exists_prime_over_annihilator h_arg_10645 hG (h_le_2560 0) (I := Ideal.span (padic_matrix_polynomial_condition (G (MonotoneOrbitBounds G (card ι) 0)) t))
        (IntegralPolynomialRelations_3.ideal_degree_condition.reindex_bounded_family rfl fun P hP => (mem_cone_ideal_iff_1.1 hP).1) (Ideal.span_le.2 fun P hP => mem_annihilator_iff_aeval_eq_zero.2 (mem_cone_ideal_iff_1.1 hP).2)
      refine ⟨q, hq, ?_, hqt, by simp⟩
      rw [monotone_orbit_bounds_succ]; exact h_mem_1049
    | succ k ih =>
      rcases ih with ⟨n, hn, h⟩ | ⟨p, hp, hpI, exists_ad_nilpotent_eigenvector_of_row_pairings, hk⟩
      · refine Or.inl ⟨n, hn.trans ?_, h⟩
        rw [monotone_orbit_bounds_succ]; exact (hG _).trans (IntegralPolynomialRelations_3.le_upper_bound _ _)
      · haveI := hp
        by_cases hg : IntegralPolynomialRelations_3.BoundedCentralizerWitness (G (MonotoneOrbitBounds G (card ι) (k + 1))) p t
        · obtain ⟨η, hη⟩ : ∃ η : ι → K, eval_eq_zero_of_mapped_theta_vanishing base_field η = p := gen base_field K p
          refine Or.inl ⟨MonotoneOrbitBounds G (card ι) (k + 1), le_rfl, η, And.intro (h_le_2560 _) (by rw [hη]; exact hpI), ?_⟩
          show IntegralPolynomialRelations_3.BoundedCentralizerWitness _ (eval_eq_zero_of_mapped_theta_vanishing base_field η) t
          rw [hη]; exact hg
        · obtain ⟨P, hP, h_loc_11712, hPp⟩ : ∃ P : MapComplexityBound ι, ZeroFreePolydisc (G (MonotoneOrbitBounds G (card ι) (k + 1))) P ∧ aeval t P = 0 ∧ P ∉ p := by
            by_contra hc
            push_neg at hc
            exact hg (And.intro exists_ad_nilpotent_eigenvector_of_row_pairings fun P hP h0 => hc P hP h0)
          have hp' : p = Ideal.span {P ∈ p | ZeroFreePolydisc (MonotoneOrbitBounds G (card ι) (k + 1)) P} := hpI
          have hI : ideal_degree_condition (G (MonotoneOrbitBounds G (card ι) (k + 1))) (p ⊔ Ideal.span (padic_matrix_polynomial_condition (G (MonotoneOrbitBounds G (card ι) (k + 1))) t)) :=
            IntegralPolynomialRelations_3.ideal_degree_condition.reindex_bounded_family ((congrArg (· ⊔ Ideal.span (padic_matrix_polynomial_condition (G (MonotoneOrbitBounds G (card ι) (k + 1))) t)) hp').trans
              (Ideal.span_union _ _).symm) (by
                rintro Q (hQ | hQ)
                · exact hQ.2.mono (hG _)
                · exact (mem_cone_ideal_iff_1.1 hQ).1)
          obtain ⟨q, hq, hIq, h_mem_1049, hqt⟩ := exists_prime_over_annihilator h_arg_10645 hG (h_le_2560 (k + 1)) hI
            (sup_le exists_ad_nilpotent_eigenvector_of_row_pairings (Ideal.span_le.2 fun Q hQ => mem_annihilator_iff_aeval_eq_zero.2 (mem_cone_ideal_iff_1.1 hQ).2))
          haveI := hq
          have hlt : p < q := lt_of_le_of_ne (le_sup_left.trans hIq) fun e =>
            hPp (by rw [e]; exact hIq (Ideal.mem_sup_right (Ideal.subset_span (mem_cone_ideal_iff_1.2 ⟨hP, h_loc_11712⟩))))
          have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
          refine Or.inr ⟨q, hq, ?_, hqt, ?_⟩
          · rw [monotone_orbit_bounds_succ]; exact h_mem_1049
          · push_cast
            exact (add_le_add hk (le_refl 1)).trans hh
  rcases exists_residue_derivation_bounds (card ι + 1) with ⟨n, hn, h⟩ | ⟨p, hp, -, -, hk⟩
  · exact ⟨n, hn, h⟩
  · haveI := hp
    exact absurd (hk.trans (prime_height_le_card_variables p)) (by norm_cast <;> omega)

end UniformPoints_1.ValuationBasis.Y
