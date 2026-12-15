import P.ModelLiftingPrinciples_M30599
import P.IterateLeOfMonotoneBound_M79053
import P.SuccSuccSqLeEx_M13837
import P.EffectiveFormBoundMono_M69782
import P.AevalConstantsEqConstant_M80583
import P.LaurentConditionOfNormalizedGapBasis_M90030
import P.TorusApproximationOfLinearMaps_M81413

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1 Genus_1.OppositeUnipotentFactorization Genus_1.real_matrix_finite_family_condition
open HahnSeries (single)

variable {g : ℕ}

section Maps

variable {A A' : Type} [CommRing A] [CommRing A']

private theorem family_bound_map (C : FixedPairDecomposition A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).fif_100 (ρ ∘ b) = (C.fif_100 b).map ρ := by
  ext n
  simp [FixedPairDecomposition.fif_100, FixedPairDecomposition.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem laurent_equiv_compatibility (specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : laurent_series_condition a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : has_unit_multiplier 1 Φ)
    (h_loc_10489 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : has_unit_multiplier 1 Ψ)
    (h_arg_1823 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((specializes_to_endomorphism_polynomial.submodule_eq_2 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at h_analytic_55
  have h_monic_17 : laurent_series_condition a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, h_loc_10489, BaseChange.map_single_1, map_one]
  have := (specializes_to_endomorphism_polynomial.root A' a (y.map ρ) ha hu' h_monic_17).unique ⟨hΨ, h_arg_1823⟩ ⟨h_analytic_55, h1⟩
  intro z
  rw [this, hcomm]

private theorem is_unit_double_genus (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem aeval_rename_eq_map {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

end Maps

private theorem remaining_size_bounds (g : ℕ) :
    small g ^ (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) ≤ 2 ^ geometric_bound_le_ack g ∧
      (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) * (small g + 1) ≤ geometric_bound_le_ack g := by
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set A := ex s with hA
  have sq : ∀ n : ℕ, (n + 2) ^ 2 ≤ ex n := fun n => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB : s * (s + 1) + 1 ≤ A := by
    have := sq s
    nlinarith
  have eval2_smul_of_is_homogeneous : small g ≤ A := by
    refine (PolynomialIdentities_3.small_le_triple_iterate g).trans ?_
    have : ex^[3] g ≤ ex^[20 * (5 * g + 2) + 9] g := PolynomialIdentities_3.iterate_le_of_monotone_bound (by omega) g
    rwa [show 20 * (5 * g + 2) + 9 = 1 + (20 * (5 * g + 2) + 8) by omega, Function.iterate_add_apply] at this
  have h_loc_18478 : ex A < geometric_bound_le_ack g := by
    have e : ex A = ex^[20 * (5 * g + 2) + 10] g := by
      rw [hA, hs, show 20 * (5 * g + 2) + 10 = 20 * (5 * g + 2) + 8 + 1 + 1 by omega,
        Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8 + 1) g, Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8) g]
    rw [e]
    exact NatArithmetic_1.iterate_ex_lt_geometric_bound (by omega)
  constructor
  · calc small g ^ (s * (s + 1) + 1) ≤ A ^ A :=
          (Nat.pow_le_pow_left eval2_smul_of_is_homogeneous _).trans (Nat.pow_le_pow_right (by have := sq s; nlinarith) hB)
      _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ex A := rfl
      _ ≤ geometric_bound_le_ack g := h_loc_18478.le
      _ ≤ 2 ^ geometric_bound_le_ack g := Nat.lt_two_pow_self.le
  · calc (s * (s + 1) + 1) * (small g + 1) ≤ A * (A + 1) := Nat.mul_le_mul hB (by omega)
      _ ≤ (A + 2) ^ 2 := by nlinarith
      _ ≤ ex A := sq A
      _ ≤ geometric_bound_le_ack g := h_loc_18478.le

theorem height_transfer_of_proper_reduction : index_block_hypothesis := by
  intro finite_condition_of_radial_contraction g N S co hg hS co_mul_vec_eq_map_of_real_mul_vec hrange
  obtain ⟨U, _, t, SeparatingPolynomialData, ht, h_loc_20016, h_arg_10495, hsurj, huniv, noe_100⟩ := finite_condition_of_radial_contraction.has_100 g N S co hg hS hrange
  have specializes_to_endomorphism_polynomial := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let finite_size_condition_1 := SeparatingPolynomialData.map ιB
  have hCB : finite_size_condition_1.theta_value_entry_nonvanishing := BaseChange.normalized_gap_basis_map ιB h_loc_20016
  have h_loc_9423 : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have h_loc_3016 : laurent_series_condition (2 * g) (finite_size_condition_1.fif_100 (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    PolynomialRestriction_3.laurent_condition_of_normalized_gap_basis_1 hCB le_rfl _
  obtain ⟨h_arg_12639, ⟨h_ne_zero_136, h_arg_1984⟩, -⟩ := specializes_to_endomorphism_polynomial.root _ (2 * g) (finite_size_condition_1.fif_100 X) (by omega) (is_unit_double_genus hg h_loc_9423) h_loc_3016
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (SeparatingPolynomialData.exists_embedding_tensor_retraction co p)) (Sum.elim X fun _ => ιB t)
  have h_surj_36 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine PolynomialDegree_1.aeval_surjective_of_factorization γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (PolynomialDegree_1.aeval_surjective_sum_variables (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  obtain ⟨finset_spec, h_lt_557, h_loc_18427, h_arg_13795⟩ := finite_condition_of_radial_contraction.norm.1 _ _ γ₀ h_surj_36
  have scaled_root_bound := (PolynomialIdentities_3.uniform_laurent_coefficient_bound finite_condition_of_radial_contraction.norm_sq_mul_pow_le_sum_of_squares finite_condition_of_radial_contraction.root SeparatingPolynomialData hg h_loc_20016 t ht co noe_100 ιB X finset_spec h_arg_12639 h_lt_557
    (h_loc_18427 (Sum.inr (Sum.inr 0))) (fun p => h_loc_18427 (Sum.inl p)) (fun h => h_loc_18427 (Sum.inr (Sum.inl h))) h_ne_zero_136 h_arg_1984 S).1
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set B := s * (s + 1) + 1 with h_arg_4920
  have hP : ∀ l j : ℕ, ∃ P : MvPolynomial (Fin N ⊕ Fin (2 * g) ⊕ Fin 1) ℤ, Bounded_1 B P ∧
      (l ≤ 4 * g + 1 → aeval γ₀ P = (h_arg_12639 (finite_size_condition_1.f l)).coeff (-(j : ℤ))) := by
    intro l j
    by_cases hl : l ≤ 4 * g + 1
    · have hB := scaled_root_bound l hl
      by_cases hj : j ≤ s
      · obtain ⟨P, hPb, hPe⟩ := h_arg_13795 ((h_arg_12639 (finite_size_condition_1.f l)).coeff (-(j : ℤ))) (s * (s + 1)) (by
          have h2 := hB.2 (s - j)
          rw [show ((s - j : ℕ) : ℤ) - s = -(j : ℤ) by omega] at h2
          exact h2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
        exact ⟨P, hPb, fun _ => hPe⟩
      · refine ⟨0, PolynomialFactorization.bounded_zero_1 _, fun _ => ?_⟩
        rw [map_zero, hB.1 _ (by omega)]
    · exact ⟨0, PolynomialFactorization.bounded_zero_1 _, fun h => absurd h hl⟩
  choose P hPb hPe using hP
  let e : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Option (Fin N ⊕ Fin (2 * g)) :=
    Sum.elim (fun p => some (Sum.inl p)) (Sum.elim (fun h => some (Sum.inr h)) fun _ => none)
  have he : Function.Injective e := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e] at hh ⊢
    · exact hh
    · exact hh
    · exact Subsingleton.elim i i'
  choose T hle_123 hT using fun l j =>
    finite_condition_of_radial_contraction.norm.2 (Fin N ⊕ Fin (2 * g)) (small g) B (rename e (P l j)) (PolynomialFactorization.bounded_rename_of_le he (hPb l j))
  obtain ⟨ten_101, hsize⟩ := remaining_size_bounds g
  refine ⟨B, T, ten_101, fun l j => PolynomialFactorization.effective_form_bound_mono hsize (hle_123 l j), ?_⟩
  intro L R _ _ _ ρ C b Φ hC hΦ h_loc_10489 l hl j
  obtain ⟨h_loc_14091, -, h_le_1542, h_mem_990⟩ := hC
  have eval2_smul_of_is_homogeneous : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  obtain ⟨ρ₀, rfl⟩ := huniv L C eval2_smul_of_is_homogeneous h_loc_14091 h_le_1542 h_mem_990
  let κ : MvPolynomial (Fin (2 * g)) U →+* R := eval₂Hom (ρ.comp ρ₀) b
  have h_loc_10439 : κ ∘ X = b := funext fun h => eval₂Hom_X' _ _ h
  have h_loc_3300 : ∀ x, κ (ιB x) = ρ (ρ₀ x) := fun x => eval₂Hom_C _ _ x
  have h_loc_9084 : finite_size_condition_1.map κ = (SeparatingPolynomialData.map ρ₀).map ρ := by
    show FixedPairDecomposition.mk _ _ = FixedPairDecomposition.mk _ _
    congr 1
    funext i
    ext n
    simp [finite_size_condition_1, FixedPairDecomposition.map, HahnSeries.map_coeff, h_loc_3300]
  have pairing_neg_left : (finite_size_condition_1.fif_100 X).map κ = ((SeparatingPolynomialData.map ρ₀).map ρ).fif_100 b := by
    rw [← family_bound_map finite_size_condition_1 κ X, h_loc_10439, h_loc_9084]
  have hcomm := laurent_equiv_compatibility specializes_to_endomorphism_polynomial κ (by omega) (is_unit_double_genus hg h_loc_9423) h_loc_3016 h_ne_zero_136 h_arg_1984 hΦ (by rw [pairing_neg_left]; exact h_loc_10489)
  have hf : ((SeparatingPolynomialData.map ρ₀).map ρ).f l = (finite_size_condition_1.f l).map κ := by rw [← h_loc_9084]; rfl
  have h_le_6537 : (small g : R) * ρ (ρ₀ t) = 1 := by
    rw [← map_natCast ρ, ← map_natCast ρ₀, ← map_mul, ← map_mul, ht, map_one, map_one]
  rw [hT l j R _ _ h_le_6537, hf, hcomm, HahnSeries.map_coeff, ← hPe l j hl]
  congr 1
  refine aeval_rename_eq_map γ₀ e _ κ ?_ (P l j)
  rintro (p | h | i)
  · exact h_loc_3300 _
  · exact eval₂Hom_X' _ _ h
  · exact h_loc_3300 _

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
