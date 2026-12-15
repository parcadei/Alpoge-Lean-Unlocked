module
public import P.IsDedekindBound_M41487
public import P.NumberFieldCriterion_M18388

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

variable {F : Type} [Field F] [NumberField F]

private lemma projective_height_le_add_eval_weight {f : ℚ[X]} {P q : F[X]} {x : F}
    (hf : aeval x f = P.eval x * q.eval x) (hP : P.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    projective_height_1 f x ≤ polynomial_value_height_1 P x + tuple_height_weight (q.eval x) := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := prime_support x ∪ prime_support (P.eval x) ∪ prime_support (q.eval x)
  have h_loc_23654 (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    simp [s, (mem_valuation_support_iff hx0).2 h.ne']
  have house_zero_2 (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s := by
    simp [s, (mem_valuation_support_iff hP).2 h.ne]
  have hzero' (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (q.eval x) < 1) : v ∈ s := by
    simp [s, (mem_valuation_support_iff hq).2 h.ne]
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      Function.HasFiniteSupport fun v => ∑ᶠ (_ : Q v), A v := by
    refine s.finite_toSet.subset fun v wed_100 => ?_
    by_contra h
    have : IsEmpty (Q v) := ⟨fun hv' => h (hQ v hv')⟩
    exact wed_100 (finsum_of_isEmpty _)
  have key (v : HeightOneSpectrum (𝓞 F))
      (h : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) :
      (1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1) ∨ v.valuation F (q.eval x) < 1 := by
    rw [hf, map_mul] at h
    by_contra hc
    push Not at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    rcases h with h | h
    · exact absurd h (not_lt.2 h₁)
    · exact absurd h (not_lt.2 (one_le_mul h₂ h₃))
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1)
    fun v h => (key v h).elim (fun h' => h'.elim (h_loc_23654 v) (house_zero_2 v)) (hzero' v)
  have hD := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (h_loc_23654 v) (house_zero_2 v)
  have int_109 := hfin (fun v => v.valuation F (q.eval x) < 1) hzero'
  have exists_ad_nilpotent_eigenvector_of_row_pairings (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v +
          ∑ᶠ (_ : v.valuation F (q.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs <;> first
      | linarith [hA v]
      | (rcases key v ‹_› with h | h <;> contradiction)
  rw [projective_height_1, polynomial_value_height_1, tuple_height_weight, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hD int_109]
  exact finsum_le_finsum hT (hD.add int_109) exists_ad_nilpotent_eigenvector_of_row_pairings

private lemma iterated_growth_bounds_4 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (G (G g) + 1) ^ 2 + G (G g) ≤ G' g ∧
      G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
  have hh : G (G g) ≤ G^[2] g := le_rfl
  have h₀ := hG.1.add_le_iterate_succ_of_le_iterate_2 2 g
  have h₁ : 1 ≤ G^[2] g := by omega
  have h₂ : 2 ≤ G^[2] g := by omega
  have h₃ : G (G g) + 1 ≤ G^[3] g := hG.1.lev_100 hh h₁
  have h₄ : (G (G g) + 1) ^ 2 ≤ G^[4] g := hG.1.pow_le_span_bounded_monomials h₃ (hG.1.up h₂ (by norm_num))
  have h₅ : (G (G g) + 1) ^ 2 + G (G g) ≤ G^[5] g := hG.1.lev_100 h₄ (hG.1.up hh (by norm_num))
  have h₆ : 2 * (G (G g) + 1) ≤ G^[4] g := hG.1.mat_101 (hG.1.up h₂ (by norm_num)) h₃
  have h₇ : 2 * (G (G g) + 1) * G (G g) ≤ G^[5] g := hG.1.mat_101 h₆ (hG.1.up hh (by norm_num))
  have h₈ : 2 * (G (G g) + 1) * G (G g) + 1 ≤ G^[6] g :=
    hG.1.lev_100 h₇ (hG.1.up h₁ (by norm_num))
  have h₉ : G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G^[7] g :=
    hG.1.mat_101 (hG.1.up hh (by norm_num)) h₈
  exact ⟨hG.le h₅ (by norm_num), hG.le h₉ (by norm_num)⟩

theorem number_field_bound_8 : field_bound_of_lift_and_solution_bound := by
  intro G G' hG com_102 scaled_root_bound hint h_loc_11972 F _ _ g₀ hF h_loc_17868 g P hg hP hsep x hx
  have h_le_7478 : g ≤ G g := (hG.1.weight_lt_of_boundary_bound g).le
  have h_le_5658 : G g ≤ G (G g) := (hG.1.weight_lt_of_boundary_bound (G g)).le
  have hinj : Function.Injective (Int.castRingHom F) := RingHom.injective_int _
  obtain ⟨f, hf, pairing_sub_left, q, hfq⟩ := hint g F P (hF.trans hg) hP hsep
  have tan_101 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, Polynomial.map_eq_zero_iff hinj] at hfq
    exact pairing_sub_left.ne_zero (by rw [hfq, Polynomial.map_zero])
  have exists_weighted_homogeneous_monic_relation : (f.map (Int.castRingHom ℚ)).natDegree = P.natDegree + q.natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _),
      ← natDegree_map_eq_of_injective hinj f, hfq, natDegree_mul hsep.ne_zero tan_101]
  have heval (y : F) : aeval y (f.map (Int.castRingHom ℚ)) = P.eval y * q.eval y := by
    rw [← eval_mul, ← hfq, eval_map, aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ F).comp (Int.castRingHom ℚ)) (Int.castRingHom F)]
  have h_loc_3991 : polynomial_growth_in_rational_combinations (G g) (P * q) := by
    rw [← hfq]
    refine ⟨natDegree_map_le.trans hf.1, fun k => ?_⟩
    rw [coeff_map, eq_intCast, height_int_cast_1]
    have h₁ : |((f.coeff k : ℤ) : ℝ)| ≤ G g := by exact_mod_cast hf.2 k
    have h₂ : (1 : ℝ) ≤ G g := by
      have := hG.1.add_two_le_majorant_1 g
      exact_mod_cast (by omega : 1 ≤ G g)
    exact (Real.log_le_self (by positivity)).trans (max_le h₁ h₂)
  have hq := h_loc_11972 (G g) F P q hsep.ne_zero (hP.mono h_le_7478) h_loc_3991
  have hx0 := ht_nonneg_of_number_field x
  have hε : 1 / ((G g : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
    gcongr
  have hε₀ : 0 ≤ 1 / ((g : ℝ) + 1) := by positivity
  have height_ratio_le : 0 ≤ polynomial_value_height_1 P x :=
    div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hC₁ : ((G (G g) : ℝ) + 1) ^ 2 + G (G g) ≤ G' g := by
    exact_mod_cast (iterated_growth_bounds_4 hG g).1
  have hC₂ : (G (G g) : ℝ) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
    exact_mod_cast (iterated_growth_bounds_4 hG g).2
  by_cases h_loc_6467 : q.eval x = 0
  · have hxh := scaled_root_bound F F q (G (G g)) (G (G g)) x tan_101 hq.1 hq.2 (by simpa using h_loc_6467)
    have hdP : (P.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hP.1.trans (h_le_7478.trans h_le_5658)
    calc ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ P.natDegree * ht x :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
      _ ≤ G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) := by
          refine mul_le_mul hdP (by exact_mod_cast hxh) hx0 (Nat.cast_nonneg _)
      _ ≤ polynomial_value_height_1 P x + G' g := by linarith
  have h₁ := h_loc_17868 (G g) f (hg.trans h_le_7478) hf pairing_sub_left x (by rw [heval]; exact mul_ne_zero hx h_loc_6467)
  rw [exists_weighted_homogeneous_monic_relation, Nat.cast_add] at h₁
  have h₂ := projective_height_le_add_eval_weight (heval x) hx h_loc_6467
  have h₃ := number_field_criterion_6 F (q.eval x) h_loc_6467
  have h₄ := com_102 F q q.natDegree (G (G g)) x le_rfl hq.2
  have hdi_100 : (q.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hq.1
  have h₅ : ((q.natDegree : ℝ) + 1) * ((G (G g) : ℝ) + 1) ≤ ((G (G g) : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  have h₆ := mul_le_mul_of_nonneg_right hε hx0
  linarith

end Corollaries_1.NumberFieldPolynomials_4
