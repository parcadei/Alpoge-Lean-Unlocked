module
public import P.ExtensionDegreeCondition_M52356

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial

private theorem exists_rat_re_im_sq {S : Set ℂ} (hS : Corollaries_1.complex_set_condition_1 S)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) {z : ℂ} (hz : z ∈ S) :
    ∃ p : ℚ × ℚ, (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := hS z hz 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z hz 1 h1
  have e₀ := Complex.sq_norm (z - 0)
  have e₁ := Complex.sq_norm (z - 1)
  rw [hq₀, Complex.normSq_apply] at e₀
  rw [hq₁, Complex.normSq_apply] at e₁
  simp only [sub_zero, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at e₀ e₁
  have twisted_real_part_cosine_bound : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = z.re := by linear_combination (e₀ - e₁) / 2
  refine ⟨((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2), ?_, ?_⟩
  · push_cast
    exact twisted_real_part_cosine_bound
  · push_cast
    linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + z.re) * twisted_real_part_cosine_bound

private noncomputable def rational_pair_poly (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem rational_pair_poly_monic (p : ℚ × ℚ) : (rational_pair_poly p).Monic := by
  unfold rational_pair_poly
  monicity!

private theorem rational_pair_degree_eq_two (p : ℚ × ℚ) : (rational_pair_poly p).natDegree = 2 := by
  unfold rational_pair_poly
  compute_degree!

private theorem rational_pair_poly_irreducible {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (rational_pair_poly p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [rational_pair_degree_eq_two]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [rational_pair_poly] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem rational_pair_poly_injective : Function.Injective rational_pair_poly := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [rational_pair_poly, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem mem_conjugate_pair {z z₀ : ℂ} (twisted_real_part_cosine_bound : z.re = z₀.re)
    (has_fderiv_at_im_of_has_deriv_at : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 has_fderiv_at_im_of_has_deriv_at with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext twisted_real_part_cosine_bound h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using twisted_real_part_cosine_bound)
      (by simpa using h)))

theorem finite_polynomial_bound_6 : multivariate_number_field_condition_1 := by
  intro B hH S hS h0 h1 hB
  by_contra hlt
  obtain ⟨T', h_arg_11975, h_loc_21551⟩ :=
    Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hlt))
  obtain ⟨T, rfl⟩ := (Set.finite_of_encard_eq_coe h_loc_21551).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at h_loc_21551
  have hTcard : T.card = 5 := by exact_mod_cast h_loc_21551
  have hTS : ∀ z ∈ T, z ∈ S ∧ z.im ≠ 0 := fun z hz ↦ h_arg_11975 hz
  have key : ∀ z, ∃ p : ℚ × ℚ, z ∈ S → (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨p, hp⟩ := exists_rat_re_im_sq hS h0 h1 hz
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose g hg using key
  have hlo_133 : ∀ p ∈ T.image g, (T.filter (g · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card (t := {z₀, (starRingEnd ℂ) z₀}) fun z hz ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨h_loc_16434, h_ne_zero_105⟩ := Finset.mem_filter.1 hz
    obtain ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ := hg z (hTS z h_loc_16434).1
    obtain ⟨h_le_534, h_arg_10630⟩ := hg z₀ (hTS z₀ hz₀).1
    exact mem_conjugate_pair (by rw [← twisted_real_part_cosine_bound, ← h_le_534, h_ne_zero_105]) (by rw [← has_fderiv_at_im_of_has_deriv_at, ← h_arg_10630, h_ne_zero_105])
  have h3 : 3 ≤ (T.image g).card := by
    have := Finset.card_le_mul_card_image T 2 hlo_133
    omega
  obtain ⟨V, h_loc_1727, h_loc_15206⟩ := Finset.exists_subset_card_eq h3
  have hpos : ∀ p ∈ V, 0 < p.2 := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (h_loc_1727 hp)
    have h := (hg w (hTS w hw).1).2
    have : (0 : ℝ) < ((g w).2 : ℝ) := by
      rw [h]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hTS w hw).2).symm
    exact_mod_cast this
  set f := ∏ p ∈ V, rational_pair_poly p with hf
  have hirr : ∀ p ∈ V, Irreducible (rational_pair_poly p) :=
    fun p hp ↦ rational_pair_poly_irreducible (hpos p hp)
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ eva_108 ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ eva_108 (rational_pair_poly_injective ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (rational_pair_poly_monic p)
      (rational_pair_poly_monic q) hd ?_).symm
    rw [rational_pair_degree_eq_two, rational_pair_degree_eq_two]
  have exists_weighted_homogeneous_monic_relation : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ rational_pair_poly_monic p]
    simp [rational_pair_degree_eq_two, h_loc_15206]
  have hinj : Set.InjOn (fun z ↦ (g z).1) {z ∈ S | z.im = 0} := by
    intro z hz w hw h
    apply Complex.ext
    · rw [← (hg z hz.1).1, ← (hg w hw.1).1]
      exact_mod_cast h
    · rw [hz.2, hw.2]
  have hsub : (fun z ↦ (g z).1) '' {z ∈ S | z.im = 0} ⊆ Prod.fst '' polynomial_solution_set 2 f := by
    rintro _ ⟨z, ⟨h_mem_158, h_loc_24426⟩, rfl⟩
    have hsq : IsSquare (f.eval (g z).1) := by
      rw [hf, eval_prod]
      refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (h_loc_1727 hp)
      obtain ⟨t, ht⟩ := hS z h_mem_158 w (hTS w hw).1
      refine ⟨t, ?_⟩
      have e := Complex.sq_norm (z - w)
      rw [ht, Complex.normSq_apply] at e
      simp only [Complex.sub_re, Complex.sub_im, h_loc_24426] at e
      apply Rat.cast_injective (α := ℝ)
      simp only [rational_pair_poly, eval_add, eval_pow, eval_sub, eval_X, eval_C]
      push_cast
      rw [(hg z h_mem_158).1, (hg w (hTS w hw).1).1, (hg w (hTS w hw).1).2]
      linear_combination -e
    obtain ⟨y, hy⟩ := hsq
    exact ⟨((g z).1, y), show y ^ 2 = _ by rw [hy, sq], rfl⟩
  have hle := hinj.encard_image.symm.le.trans
    ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _))
  exact (hB.trans_le (hle.trans (hH f exists_weighted_homogeneous_monic_relation hsep.squarefree))).false

end Corollaries_1.ArithmeticHeights_1
