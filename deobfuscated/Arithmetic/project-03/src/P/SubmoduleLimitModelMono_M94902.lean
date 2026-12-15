module
public import P.ArithmeticDegreeCondition_M12419

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

private lemma ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma degree_le_mono {k : Type} [Field k] {P : k[X][X]} {g₁ g₂ : ℕ} (h : DegreeLe_1 P g₁)
    (hg : g₁ ≤ g₂) : DegreeLe_1 P g₂ :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private lemma submodule_limit_model_mono_1 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g₁ g₂ : ℕ} {H : ℝ} (h : SubmoduleLimitModel F t y g₁ H f) (hg : g₁ ≤ g₂) : SubmoduleLimitModel F t y g₂ H f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h1, h2, h3⟩ := h
  exact ⟨A, B, hB, degree_le_mono hA hg, h_le_2249.trans hg, h1, h2, h3⟩

private lemma projective_point_field_condition_mono_1 {k F L M : Type} [Field k] [Field F] [NumberField F] [Field L]
    [Algebra k L] [Fintype M] {D : M → Derivation k L L} {z : FieldValuedPoint L F} {S : Finset L}
    {Ξ : M → Finset L} {E E' : ℝ}
    (h : projective_point_field_condition D z S Ξ E) (hE : E ≤ E') : projective_point_field_condition D z S Ξ E' :=
  fun a b ha hb hw => (h a b ha hb hw).trans hE

private lemma iterate_growth_inequalities {G : ℕ → ℕ} (h_loc_12207 : iterate_and_jump_growth_laws) (hG : Num_100 G) (g n : ℕ) :
    G^[40] g ≤ G^[99] g ∧ 2 * G^[40] g ≤ G^[99] g ∧
      G^[40] (g + G^[40] g + n) + G^[40] g ≤ G^[99] (g + n) := by
  obtain ⟨-, -, -, hmono, h_arg_3746, -⟩ := h_loc_12207 G hG
  have hsum : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b :=
    fun i b x y hx hy => (h_arg_3746 i b x y hx hy).1
  refine ⟨hmono 40 99 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc 2 * G^[40] g = G^[40] g + G^[40] g := by ring
      _ ≤ G^[41] g := hsum 40 g _ _ le_rfl le_rfl
      _ ≤ G^[99] g := hmono 41 99 g g (by norm_num) le_rfl
  · have hb : g + n ≤ G^[40] (g + n) := hmono 0 40 (g + n) (g + n) (by norm_num) le_rfl
    have hgb : G^[40] g ≤ G^[40] (g + n) := hmono 40 40 g (g + n) le_rfl (by omega)
    have h1 : g + G^[40] g + n ≤ G^[41] (g + n) := by
      have : g + n + G^[40] g ≤ G^[41] (g + n) := hsum 40 (g + n) (g + n) (G^[40] g) hb hgb
      omega
    have h2 : G^[40] (g + G^[40] g + n) ≤ G^[81] (g + n) := by
      rw [show 81 = 40 + 41 from rfl, Function.iterate_add_apply]
      exact hmono 40 40 _ _ le_rfl h1
    have h3 : G^[40] g ≤ G^[81] (g + n) := hmono 40 81 g (g + n) (by norm_num) (by omega)
    exact (hsum 81 (g + n) _ _ h2 h3).trans (hmono 82 99 (g + n) (g + n) (by norm_num) le_rfl)

private lemma lt_encard_diff_of_add_le {α : Type} {T B : Set α} {a b c : ℕ} (hT : (a : ℕ∞) < T.encard)
    (hB : B.encard ≤ b) (h : c + b ≤ a) : (c : ℕ∞) < (T \ B).encard := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have : T.encard ≤ (a : ℕ∞) :=
    calc T.encard ≤ (T \ B).encard + B.encard := Set.encard_le_encard_sdiff_add_encard T B
      _ ≤ c + b := add_le_add hc hB
      _ = ((c + b : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ a := by exact_mod_cast h
  exact absurd hT (not_lt.mpr this)

private lemma sum_height_product_bound {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [NumberField F]
    (c : ι → F) (p : κ → F) (a b : ℕ) (gp X e : ℝ) (hgp : 0 < gp) (hX : 0 ≤ X) (hab : 2 * a ≤ b)
    (hc : ∑ j, ht (c j) ≤ a * X) (hp : ∑ l, ht (p l) ≤ a * X) :
    ((1 / gp) * (∑ j, Height.logHeight₁ (c j) + ∑ l, Height.logHeight₁ (p l)) + e) / finrank ℚ F ≤
      b * X / gp + max 0 e := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have has_matrix_derivative_at_ratio : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have exh_100 : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    unfold ht
    field_simp
  simp only [exh_100, ← Finset.mul_sum]
  have key : ((1 / gp) * (finrank ℚ F * ∑ j, ht (c j) + finrank ℚ F * ∑ l, ht (p l)) + e) /
      finrank ℚ F = (∑ j, ht (c j) + ∑ l, ht (p l)) / gp + e / finrank ℚ F := by
    field_simp
  rw [key]
  have hsum : ∑ j, ht (c j) + ∑ l, ht (p l) ≤ b * X :=
    calc ∑ j, ht (c j) + ∑ l, ht (p l) ≤ (2 * a : ℕ) * X := by push_cast; linarith
      _ ≤ b * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hX
  refine add_le_add (div_le_div_of_nonneg_right hsum hgp.le) ?_
  rcases le_total 0 e with he | he
  · exact (div_le_self he hd).trans (le_max_right _ _)
  · exact (div_nonpos_of_nonpos_of_nonneg he (by linarith)).trans (le_max_left _ _)

theorem number_field_multivariate_condition_1 : number_field_polynomial_bound_104 := by
  intro h_loc_12207 h_arg_9358 h_arg_7152 h_loc_20581 h_arg_842 h_arg_5102 h_subset_62 h_loc_108 h_arg_7112 G G' h_le_8207 h_loc_8440
  obtain ⟨hG, hGG'⟩ := h_le_8207
  have hBS := h_arg_842 h_subset_62 h_loc_12207 h_arg_7112 h_loc_20581 G hG h_loc_8440
  have h_mem_380 := h_arg_5102 h_subset_62 h_loc_12207 G hG h_loc_8440
  have h_loc_20953 := h_arg_7152 h_arg_9358
  intro N Q err h_le_6850 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T orbit_height h_loc_9617 exists_weighted_homogeneous_monic_relation h_loc_19600 hq
    h_loc_5804 hΦ h𝒰 hS hg' hQ hT
  obtain ⟨Z, ν, _, _, _, ρ, c, co, 𝒲, B, hcard, hρ, hSc, h_arg_11261, h_arg_1941, h_arg_3257, h_le_2768, hB, h_loc_8005⟩ :=
    hBS F K P₀ t y D g H A M φ P q Φ 𝒰 S orbit_height h_loc_9617 exists_weighted_homogeneous_monic_relation h_loc_19600 h_loc_5804 hΦ h𝒰 hS
  obtain ⟨hlo_139, h2, h_loc_18314⟩ := iterate_growth_inequalities h_loc_12207 hG g (N g')
  have h_le_1180 : G^[40] g ≤ g' := hlo_139.trans ((hGG' g).trans hg')
  set T' : Set ((M ⊕ ν → F) × (M → M ⊕ ν → F)) := {complex_coordinate_components | ∃ (x : M → poi_100 F K) (z : FieldValuedPoint P.L F),
    (∀ i, x i ∈ T ∧ x i ∉ B) ∧ CompatiblePointEvaluation P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧
      polynomial_direction_condition_2 ρ c complex_coordinate_components.1 complex_coordinate_components.2 ∧ (∀ i, complex_coordinate_components.1 (.inl i) = value_1 (x i) t) ∧
      (∀ u ∈ 𝒰, complex_coordinate_components.1 (.inr (co u)) = z.val u ∧
        ∀ s, complex_coordinate_components.2 s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
      ∑ l, ht (complex_coordinate_components.1 l) ≤ G^[40] g * (1 + H + ∑ i, (ht (value_1 (x i) t) + ht (value_1 (x i) y)))}
  have h_loc_4235 : point_set_condition (N g') T' := by
    intro R hlo_118 h_loc_23105
    have h_loc_17789 : (G^[40] (g + G^[40] g + N g') : ℕ∞) < (T \ B).encard :=
      lt_encard_diff_of_add_le hT h_le_2768 (h_loc_18314.trans (hGG' _))
    obtain ⟨x, h_loc_6446, h_arg_6436, hxR⟩ := h_mem_380 F K P₀ t y D (g + G^[40] g) (N g') H A M φ P Φ 𝒲 R (T \ B) orbit_height
      (degree_le_mono exists_weighted_homogeneous_monic_relation (Nat.le_add_right _ _)) (by omega)
      (fun f => submodule_limit_model_mono_1 (hΦ f) (Nat.le_add_right _ _))
      (fun O hO => ⟨(hB O hO.2).1, (hB O hO.2).2.2.1⟩)
      (fun h hh => ⟨(h_arg_3257 h hh).1.trans (Nat.le_add_left _ _), (h_arg_3257 h hh).2⟩) hlo_118 h_loc_23105 h_loc_17789
    have hstab : ∀ j, ∀ f ∈ (Sum.elim q x j).1, D f ∈ (Sum.elim q x j).1 := by
      rintro (j | i) f hf
      · exact hq j f hf
      · exact (hB (x i) (h_loc_6446 i).2).2.2.2 f hf
    obtain ⟨z, hz⟩ := h_loc_108 F K D (A ⊕ M) P (Sum.elim q x) hstab
    obtain ⟨h_arg_3711, p, v, hV, exists_ad_nilpotent_eigenvector_of_row_pairings, h_arg_10710, h_arg_11997⟩ := h_loc_8005 x z (fun i => (h_loc_6446 i).2) hz h_arg_6436
    refine ⟨(p, v), ⟨x, z, fun i => ⟨(h_loc_6446 i).1, (h_loc_6446 i).2⟩, hz, h_arg_3711, hV, exists_ad_nilpotent_eigenvector_of_row_pairings, h_arg_10710, h_arg_11997⟩, ?_⟩
    have hpx : (p ∘ Sum.inl) = fun i => value_1 (x i) t := funext exists_ad_nilpotent_eigenvector_of_row_pairings
    change MvPolynomial.eval (p ∘ Sum.inl) R ≠ 0
    rw [hpx]
    exact hxR
  obtain ⟨⟨p, v⟩, h_arg_5861, h_loc_18716⟩ := h_le_6850 g' Z M ν ρ (hcard.trans h_le_1180)
    (fun i => (h_arg_7112 (Z ⊕ M ⊕ ν) Empty (G^[40] g) g' (ρ i) 0).1 h_le_1180 (hρ i)) F hQ c T'
    (fun complex_coordinate_components h_loc_17970 => by obtain ⟨x, z, -, -, -, hV, -⟩ := h_loc_17970; exact hV) h_loc_4235
  obtain ⟨x, z, h_arg_12361, hz, h_arg_3711, -, exists_ad_nilpotent_eigenvector_of_row_pairings, h_arg_10710, h_arg_11997⟩ := h_arg_5861
  refine ⟨x, z, fun i => ⟨(h_arg_12361 i).1, (hB _ (h_arg_12361 i).2).2.2.1, (hB _ (h_arg_12361 i).2).2.2.2⟩, hz,
    fun u hu => (h_arg_3711 u hu).2, ?_⟩
  intro Ξ h_loc_1905 h_loc_23822
  have hU : ∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
      ∀ s, (P.pd ∘ Sum.inr) s u ∈ z.A ∧ v s (.inr (co u)) = z.val ((P.pd ∘ Sum.inr) s u) :=
    fun u hu => ⟨(h_arg_3711 u hu).1, hz.inv u (h_arg_3711 u hu).1 (h_arg_3711 u hu).2, (h_arg_3711 u hu).2, (h_arg_10710 u hu).1,
      fun s => ⟨hz.der_100 (.inr s) u (h_arg_3711 u hu).1, (h_arg_10710 u hu).2 s⟩⟩
  have h_le_6888 : ∀ b ∈ S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩,
      z.val b ≠ 0 ∧ ∃ j, c j = z.val b := by
    intro b hb
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hb
    change z.val (algebraMap F P.L c₀) ≠ 0 ∧ ∃ j, c j = z.val (algebraMap F P.L c₀)
    rw [(hz.const c₀).2]
    exact ⟨(hS c₀ hc₀).1, hSc c₀ hc₀⟩
  have hH : 0 ≤ H :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _).trans h_loc_19600
  have hX : 0 ≤ ∑ i, (ht (value_1 (x i) t) + ht (value_1 (x i) y)) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (ht_nonneg_of_number_field _) (ht_nonneg_of_number_field _)
  refine projective_point_field_condition_mono_1
    (h_loc_20953 F F P.L Z M ν (P.pd ∘ Sum.inr) z 𝒰 co _ Ξ c p v _ hU h_le_6888 h_loc_1905 h_loc_23822 h_loc_18716) ?_
  refine sum_height_product_bound c p (G^[40] g) (G' g) _ _ _ (by positivity) (by linarith) (h2.trans (hGG' g))
    (h_arg_11261.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) h_arg_11997

end Corollaries_1.Curves_1
