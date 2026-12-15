module
public import P.Specialises_M41266

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.four_term_bounds MvPolynomial NumberField

namespace ProjectiveHeight

theorem bivariate_specialization_bound {x : ℤ} {X b : ℕ} (hX : 1 ≤ X) (h : x.natAbs ≤ X ^ b) : derivation_finset_prod x ≤ b * Real.log X := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (Nat.one_le_cast.2 hX)) ?_)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

theorem galois_coefficient_estimate (hT : projective_specialization_trace_and_eval) {γ Φ B : Type} {s : ℕ} {𝓖 : ProjectiveImageCriterion γ s Φ B} {c : γ → ℤ}
    {𝓜 : ProjectiveImageCriterion Empty s Φ B} (hs : Specialises_1 𝓖 c 𝓜) {X b κ m J₀ Q N : ℕ} (hc : ∀ g, (c g).natAbs ≤ X ^ b) (hX : 2 ≤ X)
    (hV : projective_image_height_bounds 𝓖 b κ m J₀ Q) (hN : 2 * (J₀ + Q * b ^ 2) ≤ N) {J : ℝ} (blo_104 : N * Real.log X ≤ J) {t : Fin s → ℚ}
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {ϑ : L} {w : Nat.Primes → IntegralFieldRealization L} {β : Nat.Primes → B}
    {τ : L →+* ℂ} {βi : B} (hat : SeparatingTraceRealization 𝓜 b t L ϑ) (ht : ∀ i, Height.logHeight₁ (t i) ≤ b * J)
    (hw : ∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i))))
    (hsum : J / b ≤ (∑ᶠ q : Nat.Primes, (exists_invariant_of_bounded_degree (w q) q (𝓜.val Empty.elim t ϑ (𝓜.normalized_coordinate_ratio (β q))) -
        𝓜.exi_112 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) - Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.normalized_coordinate_ratio βi))‖) :
    Bou_100 κ m J t := by
  obtain ⟨hH, hP, com_102⟩ := hT 𝓖 c 𝓜 hs
  obtain ⟨-, hfr, -, -, -, -, -, hph⟩ := hs.tree
  have exists_square_decomposition_of_quartic : 1 / 2 ≤ Real.log X :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast hX))
  have analytic_at_of_local_condition : 0 ≤ Real.log X := by linarith
  have hN' : (2 * (J₀ + Q * b ^ 2) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) analytic_at_of_local_condition).trans blo_104
  have a1 : (J₀ : ℝ) * (1 / 2) ≤ J₀ * Real.log X := mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic (Nat.cast_nonneg _)
  have a2 : (Q * b ^ 2 : ℝ) * (1 / 2) ≤ Q * b ^ 2 * Real.log X := mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic (by positivity)
  have a3 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have le_one_sub_inv_mul : (0 : ℝ) ≤ Q * b ^ 2 := by positivity
  have entry_condition : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have map_polynomial_family_comp : (b : ℝ) ≤ b ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero b
  have root : residue_weighted_subobject c (fun i => (t i : L)) ϑ 𝓖.W = 0 := by
    have := hat.root
    rwa [residue_weighted_subobject, Polynomial.eval₂_eq_eval_map, ← (hP L _).2.1, ← Polynomial.eval₂_eq_eval_map] at this
  refine hV J c t b.factorial (by linarith) (fun g => ?_) (hH hat.statement_proved_2) ht ((hP ℚ t).1 ▸ hat.ne)
    (fun f => (hP ℚ t).2.2 f ▸ hat.sep f) (Int.natCast_ne_zero.2 b.factorial_ne_zero) ?_ L ϑ w β τ βi hat.card
    ((hP L _).2.1 ▸ hat.split.1) (fun f => (hP L _).2.2 f ▸ hat.split.2 f) root (fun q => ⟨(hw q).1, fun h i => ?_⟩) ?_
  · have := mul_le_mul_of_nonneg_left ((bivariate_specialization_bound (by omega) (hc g)).trans (mul_le_mul_of_nonneg_right map_polynomial_family_comp analytic_at_of_local_condition)) entry_condition
    linarith
  · have h₁ : derivation_finset_prod (b.factorial : ℤ) ≤ b * Real.log (b + 1 : ℕ) :=
      bivariate_specialization_bound (Nat.succ_pos b) (b.factorial_le_pow.trans (Nat.pow_le_pow_left b.le_succ b))
    have h₂ : Real.log (b + 1 : ℕ) ≤ b := by
      simpa using Real.log_le_sub_one_of_pos (x := (b + 1 : ℕ)) (by positivity)
    have := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b))) entry_condition
    linarith
  · rw [com_102, hfr]
    exact (hw q).2 (not_le.1 fun hq => h (Int.natCast_dvd_natCast.2 (q.2.dvd_factorial.2 hq))) i
  · simpa only [ProjectiveImageCriterion.exi_112, com_102, hfr, hph] using hsum

theorem exists_lipschitz_remainder {I : Type} [Finite I] (f : I → ℕ) : ∃ N, ∀ i, f i ≤ N :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

end ProjectiveHeight
open ProjectiveHeight

theorem number_field_multivariate_property : number_field_polynomial_condition_61 := by
  intro hT hG hV d
  choose 𝒢 fin _ cover using fun (b s : ℕ) (S : Finset (Frame d s)) => hG (frame_family_type d s S) S s b
  have : ∀ b s S, Finite (𝒢 b s S) := fun b s S => (fin b s S).to_subtype
  choose κ J₀ Q hQ using fun (b : ℕ) (i : Σ (s : Fin d) (S : Finset (Frame d (s + 1))), 𝒢 (b + 1) (s + 1) S) =>
    hV _ _ _ _ i.2.2.1 (b + 1) (Nat.succ_pos _) b.succ_pos
  choose exists_integral_lift_of_integer h_le_4696 using fun b => exists_lipschitz_remainder (κ b)
  choose intertwining_operator_comparison h_le_2507 using fun b m => exists_lipschitz_remainder fun i => 2 * (J₀ b i m + Q b i m * (b + 1) ^ 2)
  refine ⟨fun b => exists_integral_lift_of_integer (b - 1), fun b => intertwining_operator_comparison (b - 1), fun G h_loc_213 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs module_condition_of_valuation_and_aut hdb hX eval2_smul_of_is_homogeneous blo_104 hat
    ht hw hsum => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨𝓖, h_arg_13275, c, commuting_matrix_polynomial_relation, hc⟩ := cover _ _ S X 𝓜 eval2_smul_of_is_homogeneous
  obtain ⟨H, H0, finite_place_sum, lattice_hermite_polynomial⟩ := galois_coefficient_estimate hT commuting_matrix_polynomial_relation hc hX (hQ b ⟨⟨s, module_condition_of_valuation_and_aut⟩, S, 𝓖, h_arg_13275⟩ m)
    (h_le_2507 b m ⟨⟨s, module_condition_of_valuation_and_aut⟩, S, 𝓖, h_arg_13275⟩) blo_104 hat ht hw hsum
  exact ⟨H, H0, ⟨finite_place_sum.1.trans ((h_le_4696 b _).trans (h_loc_213 (b + 1))), finite_place_sum.2⟩, lattice_hermite_polynomial⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
