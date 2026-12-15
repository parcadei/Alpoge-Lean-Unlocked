module
public import P.ExplicitInequalities_M28577
public import P.IsIntegralOfMemSubalgebra_M36751
public import P.AlgOfSizeMono_M57440

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.NumberFieldProjectiveHeights
open w_arith.log_derivative_unit_det_criterion.Algebraic_1

theorem integral_polynomial_theorem : valuation_extension_reduction_1 := by
  intro h_loc_23654 G G' hlift exists_bihomogeneous_coordinates global_valuation_condition_holds_1 genus_bound_of_growth E O g γ ι _ c ξ R hO hc hR
  have hG := hlift.1
  have up : ∀ {i : ℕ} {z : E.K}, i ≤ 99 → Alg_102 (G^[i] g) E.y z → Alg_102 (G' g) E.y z :=
    fun hi hz => alg_111 (hlift.le le_rfl hi) hz
  have coef : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {i : ℕ} {a : E.K}, i ≤ 98 →
      a ∈ gen c → Alg_102 (G^[i] g) E.y a → (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a) := by
    intro D hD i a hi ha log_height_le_of_size_bound
    have hinv : Alg_102 (G^[i + 1] g) E.y a⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (exists_bihomogeneous_coordinates.1 E _ a a log_height_le_of_size_bound log_height_le_of_size_bound).2.2.2.1
    refine ⟨?_, (hR.2.2.2 D hD).2 a ha (up (by omega) log_height_le_of_size_bound)⟩
    rcases O.mem_or_inv_mem a with h | h
    · exact Or.inl (hR.2.2.1 a ha (up (by omega) log_height_le_of_size_bound) h)
    · exact Or.inr (hR.2.2.1 a⁻¹ (inv_mem ha) (up (by omega) hinv) h)
  have exh_100 : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : E.K,
      IsAlgebraic (gen c) x → Alg_102 g E.y x → IsIntegral R (D x / x) := by
    intro D hD x hxa log_height_le_of_size_bound
    by_cases hx : x = 0
    · rw [hx, div_zero]
      exact isIntegral_zero
    have hxi := hxa.isIntegral
    obtain ⟨exists_weighted_homogeneous_monic_relation, hPc⟩ := genus_bound_of_growth E g γ c x hc log_height_le_of_size_bound hxa
    set p := (minpoly (gen c) x).map (algebraMap (gen c) E.K) with h_arg_135
    have hpx : p.eval x = 0 := by rw [h_arg_135, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    have hpd : p.derivative.eval x = Polynomial.aeval x (minpoly (gen c) x).derivative := by
      rw [h_arg_135, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact (minpoly.irreducible hxi).separable.aeval_derivative_ne_zero (minpoly.aeval _ x)
    have h_ne_zero_1056 : x * p.derivative.eval x ≠ 0 := mul_ne_zero hx hd
    have h_loc_17906 : Alg_102 (G^[3] g) E.y (x * p.derivative.eval x)⁻¹ := by
      have hle : p.natDegree ≤ G g := by rw [h_arg_135, Polynomial.natDegree_map]; exact exists_weighted_homogeneous_monic_relation
      have h2 : G^[2] g = G (G g) := rfl
      have h_loc_15676 : 2 * (G g + 2) ≤ G^[2] g := by
        have h4 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [h2]
        nlinarith [hG.2 (G g)]
      have hw : ∀ l, Alg_102 (G^[2] g) E.y ((fun o : Option ℕ => o.elim x p.coeff) l) := by
        rintro (_ | n)
        · exact alg_111 (hG.le_iterate_of_growth 2 g) log_height_le_of_size_bound
        · refine alg_111 (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) ?_
          show Alg_102 (G^[1] g) E.y (((minpoly (gen c) x).map (algebraMap (gen c) E.K)).coeff n)
          rw [Polynomial.coeff_map]
          exact hPc n
      rw [Function.iterate_succ_apply']
      refine (exists_bihomogeneous_coordinates.2.1 E (G^[2] g) (Option ℕ)).1 _ _ hw
        ⟨1, universal_coefficient_polynomial (p.natDegree + 1), ⟨by simp, ?_⟩, ?_, ?_, ?_⟩
      · rw [← C_1, C_apply, sum_nat_abs_coeff_monomial_2]
        exact Nat.one_le_two_pow
      · obtain ⟨h1, h3⟩ := sum_nat_abs_coeff_le_sq (p.natDegree + 1)
        refine ⟨h1.trans (by omega), h3.trans ?_⟩
        calc (p.natDegree + 1) * (p.natDegree + 1) ≤ 2 ^ (p.natDegree + 1) * 2 ^ (p.natDegree + 1) :=
              Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.lt_two_pow_self).le
          _ = 2 ^ (p.natDegree + 1 + (p.natDegree + 1)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ G^[2] g := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [eval_eq_mul_derivative]
        exact h_ne_zero_1056
      · rw [eval_eq_mul_derivative, map_one, mul_inv_cancel₀ h_ne_zero_1056]
    have h_loc_11870 : IsAlgebraic (gen c) (x * p.derivative.eval x)⁻¹ := by
      refine IsAlgebraic.inv ?_
      have hmem : x * p.derivative.eval x ∈ Algebra.adjoin (gen c) {x} := by
        rw [hpd]
        exact mul_mem (Algebra.subset_adjoin rfl) (Polynomial.aeval_mem_adjoin_singleton _ _)
      exact (IsIntegral.of_mem_of_fg _ hxi.fg_adjoin_singleton _ hmem).isAlgebraic
    obtain ⟨-, one_sub_commutes_ad⟩ := genus_bound_of_growth E (G^[3] g) γ c _
      ⟨hc.1.trans (hG.le_iterate_of_growth 3 g), hc.2.1.trans (hG.le_iterate_of_growth 3 g),
        fun l => alg_111 (hG.le_iterate_of_growth 3 g) (hc.2.2 l)⟩ h_loc_17906 h_loc_11870
    set q := (minpoly (gen c) (x * p.derivative.eval x)⁻¹).map (algebraMap (gen c) E.K) with h_arg_8980
    have h_loc_6467 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by
      rw [h_arg_8980, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    refine monic_coeff_integrality D h_loc_23654 hR.1 (hR.2.2.2 D hD).1 ((minpoly.monic hxi).map _)
      ((minpoly.monic h_loc_11870.isIntegral).map _) ?_ hx hpx hd h_loc_6467
    rintro a (ha | ha)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 1) (by norm_num) (SetLike.coe_mem _) (hPc n)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 4) (by norm_num) (SetLike.coe_mem _) (one_sub_commutes_ad n)
  have hfin : {x | IsAlgebraic (gen c) x ∧ Alg_102 g E.y x ∧ x ∈ O}.Finite :=
    (global_valuation_condition_holds_1 E g hc.1).1.subset fun x hx => hx.2.1
  set T := hfin.toFinset
  have hT : ∀ x, x ∈ (T : Set E.K) ↔ IsAlgebraic (gen c) x ∧ Alg_102 g E.y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ E.K := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set E.K) = Algebra.adjoin ℚ ((R : Set E.K) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set E.K), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs log_height_le_of_size_bound h_loc_7349 => le_sup_right (a := R) (Algebra.subset_adjoin ((hT s).2 ⟨hs, log_height_le_of_size_bound, h_loc_7349⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs log_height_le_of_size_bound => is_integral_trans le_sup_left (exh_100 D hD s hs log_height_le_of_size_bound)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun t ht => ((hT t).1 ht).2.2) :
      R ⊔ Algebra.adjoin ℚ (T : Set E.K) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact is_integral_trans le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hra, hrs, -⟩ := (hT r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (is_integral_of_mem_subalgebra_3 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (is_integral_trans le_sup_left (exh_100 D hD r hra hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu wed_100 =>
      rw [map_add]
      exact hu.add wed_100
    | mul u v hu' hv' hu wed_100 =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((is_integral_of_mem_subalgebra_3 hu').mul wed_100).add ((is_integral_of_mem_subalgebra_3 hv').mul hu)

end w_arith.log_derivative_unit_det_criterion
