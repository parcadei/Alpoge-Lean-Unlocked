import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open _root_.w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ}

private def lex_coordinate (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

private theorem lex_coordinate_injective : Function.Injective lex_coordinate := by
  intro z w h
  simp only [lex_coordinate, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private def complex_coordinate (b : Fin d → ℂ) (i : Fin d) : ℂ := (monic_of_monic_specializations b).roots.toList.getD i 0

private theorem roots_length_eq_degree (hR : analytic_differentiation_condition) (b : Fin d → ℂ) : (monic_of_monic_specializations b).roots.toList.length = d := by
  obtain ⟨-, exists_weighted_homogeneous_monic_relation, -⟩ := hR d b
  rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, exists_weighted_homogeneous_monic_relation]

private theorem monic_polynomial_eq_prod_linear (hR : analytic_differentiation_condition) (b : Fin d → ℂ) :
    monic_of_monic_specializations b = ∏ i, (X - C (complex_coordinate b i)) := by
  obtain ⟨h_monic_17, exists_weighted_homogeneous_monic_relation, -⟩ := hR d b
  have hl := roots_length_eq_degree hR b
  have hcard : (monic_of_monic_specializations b).roots.card = (monic_of_monic_specializations b).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
  calc monic_of_monic_specializations b = ((monic_of_monic_specializations b).roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic_17 hcard).symm
    _ = (((monic_of_monic_specializations b).roots.toList.map fun a => X - C a)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = ∏ i, (X - C (complex_coordinate b i)) := by
        rw [← Fin.prod_univ_getElem]
        refine Fintype.prod_equiv (finCongr (by simp [hl])) _ _ fun i => ?_
        have hi : (i : ℕ) < (monic_of_monic_specializations b).roots.toList.length := by simpa using i.2
        simp [complex_coordinate, List.getElem?_eq_getElem hi]

private theorem root_enumeration_injective (hR : analytic_differentiation_condition) (b : Isn_100 d) : Function.Injective (complex_coordinate b.1) := by
  intro i j h
  have hl := roots_length_eq_degree hR b.1
  have hn : ((monic_of_monic_specializations b.1).roots.toList).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact nodup_roots b.2
  have hi : (i : ℕ) < (monic_of_monic_specializations b.1).roots.toList.length := by rw [hl]; exact i.2
  have hj : (j : ℕ) < (monic_of_monic_specializations b.1).roots.toList.length := by rw [hl]; exact j.2
  simp only [complex_coordinate, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact Fin.ext (hn.getElem_inj_iff.mp h)

private def nonsingular_coordinate (b : Isn_100 d) (i : Fin d) : ℂ :=
  complex_coordinate b.1 (Tuple.sort (fun j => lex_coordinate (complex_coordinate b.1 j)) i)

private theorem monic_polynomial_eq_prod_linear_1 (hR : analytic_differentiation_condition) (b : Isn_100 d) : monic_of_monic_specializations b.1 = ∏ i, (X - C (nonsingular_coordinate b i)) := by
  rw [monic_polynomial_eq_prod_linear hR b.1]
  exact (Equiv.prod_comp _ fun i => X - C (complex_coordinate b.1 i)).symm

private theorem root_coordinates_strict_mono (hR : analytic_differentiation_condition) (b : Isn_100 d) :
    StrictMono fun i => toLex ((nonsingular_coordinate b i).re, (nonsingular_coordinate b i).im) := by
  have hm := Tuple.monotone_sort fun j => lex_coordinate (complex_coordinate b.1 j)
  exact hm.strictMono_of_injective
    (lex_coordinate_injective.comp ((root_enumeration_injective hR b).comp (Tuple.sort _).injective))

private theorem nonsingular_coordinate_injective (hR : analytic_differentiation_condition) (b : Isn_100 d) : Function.Injective (nonsingular_coordinate b) :=
  (root_enumeration_injective hR b).comp (Tuple.sort _).injective

private theorem exists_perm_matching_roots (hR : analytic_differentiation_condition) (b : Isn_100 d) (a : Fin d → ℂ)
    (h : monic_of_monic_specializations b.1 = ∏ i, (X - C (a i))) : ∃ σ : Perm (Fin d), ∀ i, nonsingular_coordinate b (σ i) = a i := by
  have key : ∀ c : Fin d → ℂ, (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := by
    intro c
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (c i)) = (fun a => X - C a) ∘ c from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots : Finset.univ.val.map a = Finset.univ.val.map (nonsingular_coordinate b) := by
    rw [← key, ← key, ← h, ← monic_polynomial_eq_prod_linear_1 hR b]
  have hmem : ∀ i, ∃ j, nonsingular_coordinate b j = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    rw [hroots, Multiset.mem_map] at this
    obtain ⟨j, -, hj⟩ := this
    exact ⟨j, hj⟩
  choose τ hτ using hmem
  have hsurj : Function.Surjective τ := fun j => by
    have : nonsingular_coordinate b j ∈ Finset.univ.val.map a := by
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact ⟨i, nonsingular_coordinate_injective hR b (by rw [hτ, hi])⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hτ⟩

open Classical in
private def complex_vector_size (z : Fin d → ℂ) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ then h.choose else 1

private theorem separation_pos_and_le {z : Fin d → ℂ} (hz : Function.Injective z) :
    0 < complex_vector_size z ∧ ∀ p r, p ≠ r → complex_vector_size z ≤ ‖z p - z r‖ := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
    have exi_115 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
      have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
      refine hδ.and ?_
      simp only [eventually_all]
      intro p r hpr
      have hpos : 0 < ‖z p - z r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hpr))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with δ hδ using hδ.le
    exact exi_115.exists
  simp only [complex_vector_size, h, ↓reduceDIte]
  exact h.choose_spec

private def permuted_coordinate_approximation (z z' : Fin d → ℂ) (ε : ℝ) (σ : Perm (Fin d)) : Prop := ∀ p, ‖z' (σ p) - z p‖ < ε

private theorem matching_perm_unique {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ τ : Perm (Fin d)}
    (hσ : permuted_coordinate_approximation z z' (complex_vector_size z / 3) σ) (hτ : permuted_coordinate_approximation z z' (complex_vector_size z / 3) τ) : σ = τ := by
  ext p
  by_contra eva_108
  set r := σ.symm (τ p)
  have hr : σ r = τ p := σ.apply_symm_apply _
  have hrp : p ≠ r := fun h => eva_108 (by rw [← hr, ← h])
  obtain ⟨hpos, hle⟩ := separation_pos_and_le hz
  have h₁ := hσ r
  have h₂ := hτ p
  rw [hr] at h₁
  have := hle p r hrp
  have h₃ : ‖z p - z r‖ ≤ ‖z' (τ p) - z r‖ + ‖z' (τ p) - z p‖ := by
    calc ‖z p - z r‖ = ‖(z' (τ p) - z r) - (z' (τ p) - z p)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

open Classical in
private def matching_perm (z z' : Fin d → ℂ) : Perm (Fin d) :=
  if h : ∃ σ, permuted_coordinate_approximation z z' (complex_vector_size z / 3) σ then h.choose else 1

private theorem matching_perm_eq_of_close {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ : Perm (Fin d)}
    (hσ : permuted_coordinate_approximation z z' (complex_vector_size z / 3) σ) : matching_perm z z' = σ := by
  have h : ∃ σ, permuted_coordinate_approximation z z' (complex_vector_size z / 3) σ := ⟨σ, hσ⟩
  simp only [matching_perm, h, ↓reduceDIte]
  exact matching_perm_unique hz h.choose_spec hσ

private theorem tendsto_matched_coordinate (hR : analytic_differentiation_condition) (b : Isn_100 d) (p : Fin d) :
    Tendsto (fun b' => nonsingular_coordinate b' (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') p)) (𝓝 b) (𝓝 (nonsingular_coordinate b p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hpos, -⟩ := separation_pos_and_le (nonsingular_coordinate_injective hR b)
  have hδ : 0 < min ε (complex_vector_size (nonsingular_coordinate b) / 3) := lt_min hε (by linarith)
  have exi_115 := ((hR d b.1).2.2.2.2 (nonsingular_coordinate b) (monic_polynomial_eq_prod_linear_1 hR b) _ hδ)
  filter_upwards [(continuous_subtype_val.tendsto b).eventually exi_115] with b' ⟨a, ha, hna⟩
  obtain ⟨σ, hσ⟩ := exists_perm_matching_roots hR b' a ha
  have h_loc_8553 : ∀ q, ‖nonsingular_coordinate b' (σ q) - nonsingular_coordinate b q‖ < min ε (complex_vector_size (nonsingular_coordinate b) / 3) := fun q => by
    rw [hσ]
    exact lt_of_le_of_lt (norm_le_pi_norm (a - nonsingular_coordinate b) q) hna
  have hm : matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') = σ :=
    matching_perm_eq_of_close (nonsingular_coordinate_injective hR b) fun q => (h_loc_8553 q).trans_le (min_le_right _ _)
  rw [hm, dist_eq_norm]
  exact (h_loc_8553 p).trans_le (min_le_left _ _)

private def weighted_witt_matrix_condition (z w : Fin d → ℂ) : Prop :=
  ∀ p q, ((z p).re < (z q).re → (w p).re < (w q).re) ∧ ((z p).im < (z q).im → (w p).im < (w q).im)

private theorem matching_perm_coordinate (hR : analytic_differentiation_condition) (b : Isn_100 d) :
    ∀ᶠ b' in 𝓝 b, weighted_witt_matrix_condition (nonsingular_coordinate b) fun p => nonsingular_coordinate b' (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') p) := by
  have ht := tendsto_matched_coordinate hR b
  have twisted_real_part_cosine_bound : ∀ p, Tendsto (fun b' => (nonsingular_coordinate b' (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') p)).re) (𝓝 b)
      (𝓝 (nonsingular_coordinate b p).re) := fun p => (Complex.continuous_re.tendsto _).comp (ht p)
  have has_fderiv_at_im_of_has_deriv_at : ∀ p, Tendsto (fun b' => (nonsingular_coordinate b' (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') p)).im) (𝓝 b)
      (𝓝 (nonsingular_coordinate b p).im) := fun p => (Complex.continuous_im.tendsto _).comp (ht p)
  unfold weighted_witt_matrix_condition
  simp only [eventually_all]
  intro p q
  refine Eventually.and ?_ ?_
  · by_cases h : (nonsingular_coordinate b p).re < (nonsingular_coordinate b q).re
    · filter_upwards [(twisted_real_part_cosine_bound p).eventually_lt (twisted_real_part_cosine_bound q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (nonsingular_coordinate b p).im < (nonsingular_coordinate b q).im
    · filter_upwards [(has_fderiv_at_im_of_has_deriv_at p).eventually_lt (has_fderiv_at_im_of_has_deriv_at q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem matching_perm_bound (hR : analytic_differentiation_condition) (b : Isn_100 d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b' in 𝓝 b, permuted_coordinate_approximation (nonsingular_coordinate b) (nonsingular_coordinate b') ε (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b')) := by
  unfold permuted_coordinate_approximation
  simp only [eventually_all]
  intro p
  have := (Metric.tendsto_nhds.mp (tendsto_matched_coordinate hR b p)) ε hε
  simpa only [dist_eq_norm] using this

private theorem matching_perms_compatible (hR : analytic_differentiation_condition) {b b' b'' : Isn_100 d}
    (h₁ : weighted_witt_matrix_condition (nonsingular_coordinate b) fun p => nonsingular_coordinate b' (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') p))
    (h₂ : weighted_witt_matrix_condition (nonsingular_coordinate b') fun p => nonsingular_coordinate b'' (matching_perm (nonsingular_coordinate b') (nonsingular_coordinate b'') p)) :
    perm_related (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b')) (matching_perm (nonsingular_coordinate b') (nonsingular_coordinate b'')) := by
  intro p q hpq hqp
  have key : ∀ (c : Isn_100 d) (i j : Fin d), i < j ↔
      (nonsingular_coordinate c i).re < (nonsingular_coordinate c j).re ∨ (nonsingular_coordinate c i).re = (nonsingular_coordinate c j).re ∧ (nonsingular_coordinate c i).im < (nonsingular_coordinate c j).im :=
    fun c i j => ((root_coordinates_strict_mono hR c).lt_iff_lt).symm.trans Prod.Lex.toLex_lt_toLex
  rw [key b] at hpq
  rw [key b'] at hqp
  rw [key b'']
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ p q).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have := (h₁ p q).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ _ _).1 h')
    · linarith

private theorem lift_one_of_compatible_mul {lift : Perm (Fin d) → MulAut (Order.DirectionalValuationData d)}
    (hmul : ∀ π π', perm_related π π' → lift (π' * π) = lift π' * lift π) : lift 1 = 1 := by
  have h := hmul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem finite_polynomial_bound_5 : auxiliary_condition_5 := by
  intro hL hR d
  obtain ⟨lift, hlift, hmul, nonvanishing_on_closed_ball_of_frequently⟩ := hL d
  refine ⟨⟨nonsingular_coordinate, fun b b' => matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b'),
    fun b b' => lift (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b')), monic_polynomial_eq_prod_linear_1 hR, root_coordinates_strict_mono hR,
    tendsto_matched_coordinate hR, ⟨fun b => ?_, fun b => ?_⟩, fun b b' => hlift _, fun b b' P hP => nonvanishing_on_closed_ball_of_frequently _ P hP⟩⟩
  · have h1 : matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b) = 1 :=
      matching_perm_eq_of_close (nonsingular_coordinate_injective hR b) fun p => by simpa using (separation_pos_and_le (nonsingular_coordinate_injective hR b)).1
    simp only [h1, lift_one_of_compatible_mul hmul]
  · have hε : 0 < complex_vector_size (nonsingular_coordinate b) / 6 := by linarith [(separation_pos_and_le (nonsingular_coordinate_injective hR b)).1]
    filter_upwards [matching_perm_bound hR b hε, matching_perm_coordinate     hR b] with b' m₁ k₁
    filter_upwards [matching_perm_bound hR b' hε,            matching_perm_coordinate hR b'] with b'' m₂ k₂
    have hm : matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b'')  =
        matching_perm (nonsingular_coordinate b') (nonsingular_coordinate b'') * matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') := by
      refine matching_perm_eq_of_close (nonsingular_coordinate_injective hR b)              fun p => ?_
      have e₁ := m₁ p
      have e₂ := m₂ (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') p)
      have := norm_sub_le_of_le e₂.le e₁.le
      simp only [Perm.mul_apply]
      calc _ = ‖(nonsingular_coordinate b'' (matching_perm (nonsingular_coordinate   b') (nonsingular_coordinate b'') (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') p)) -
              nonsingular_coordinate b' (matching_perm (nonsingular_coordinate b)    (nonsingular_coordinate b') p)) +
            (nonsingular_coordinate b' (matching_perm (nonsingular_coordinate b) (nonsingular_coordinate b') p) - nonsingular_coordinate b p)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < complex_vector_size (nonsingular_coordinate b) / 6 + complex_vector_size (nonsingular_coordinate b) / 6 := add_lt_add e₂ e₁
        _ = _ := by ring
    simp only [hm, hmul _ _ (matching_perms_compatible hR k₁       k₂)]

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
