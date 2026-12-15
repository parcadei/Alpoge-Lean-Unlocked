module
public import P.LogHeightLeSumLogHeight_M57199
public import P.ThetaEqBaseMulEval_M07004

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField AbcStatement_1 Finset
open NumberFieldTower_7
namespace NumberFieldTower_7

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem per_101 {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : Sized_1 𝓑 P₀ y g H) : 𝓑.m + 1 ≤ g := by
  have h1 := hS.model.natDegree_eq
  have h2 : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω]
    simp
  have h3 := hS.degree.1
  omega

theorem siz_100 {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : Sized_1 𝓑 P₀ y g H) : 0 ≤ H :=
  (ht_nonneg_of_number_field _).trans (hS.table 0 0 0 0)

theorem poi_101 (O : poi_100 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_1 O (f * g) = value_1 O f * value_1 O g := by
  obtain ⟨φ, hφ, -⟩ := (scheme_criterion_2 F K).1 O
  have h := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

theorem val_175 (O : poi_100 F K) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    value_1 O (f ^ n) = value_1 O f ^ n := by
  obtain ⟨φ, hφ, -⟩ := (scheme_criterion_2 F K).1 O
  have h := map_pow φ ⟨f, hf⟩ n
  rw [hφ, hφ] at h
  exact h

theorem hei_110 {𝓑 : Med_100 F K} {y : K} {H : ℝ} {O : poi_100 F K}
    (hO : Int_103 𝓑 y H O) (a : 𝓑.sta_100) : ht (value_1 O (𝓑.s a)) ≤ (a.2 + 1 : ℕ) * H := by
  obtain ⟨htm, h_loc_3150⟩ := hO.2.2 𝓑.t (Or.inl rfl)
  obtain ⟨hdm, h_diff_78⟩ := hO.2.2 (𝓑.dual a.1) (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))
  have projection_intertwines_matrix : 𝓑.t ^ (a.2 : ℕ) ∈ O.1 := pow_mem htm _
  unfold Med_100.s
  rw [poi_101 O projection_intertwines_matrix hdm, val_175 O htm]
  refine (height_mul_le_2 _ _).trans ?_
  rw [ht_pow]
  push_cast
  nlinarith [ht_nonneg_of_number_field (value_1 O 𝓑.t)]

theorem height_nat_cast (e : ℕ) : ht (e : F) = Real.log e := by
  have h := height_int_cast_1 (F := F) (e : ℤ)
  simp only [Int.cast_natCast, Nat.abs_cast] at h
  rw [h]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rw [max_eq_left (by exact_mod_cast he)]

theorem hei_115 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp only [div_mul_cancel₀ _ hd.ne']
  linarith

theorem hei_113 {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : Sized_1 𝓑 P₀ y g H) (l l' a : Fin (𝓑.m + 1)) (e : ℕ) :
    ht ((𝓑.table l l' a).eval (e : F)) ≤
      (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) := by
  set p := 𝓑.table l l' a with hp
  have exists_weighted_homogeneous_monic_relation : p.natDegree < 2 * g + 1 := by
    by_cases h0 : p = 0
    · rw [h0]; simp
    · have hle : p.natDegree + 𝓑.d a ≤ 𝓑.d l + 𝓑.d l' := 𝓑.transition_compatibility l l' a h0
      have := hS.degree_le_card_standard_monomials l
      have := hS.degree_le_card_standard_monomials l'
      omega
  rw [eval_eq_sum_range' exists_weighted_homogeneous_monic_relation]
  refine (hei_115 _ _).trans ?_
  have h_loc_5629 : ∀ i ∈ Finset.range (2 * g + 1),
      ht (p.coeff i * (e : F) ^ i) ≤ H + i * Real.log e := by
    intro i _
    refine (height_mul_le_2 _ _).trans ?_
    rw [ht_pow, height_nat_cast]
    have := hS.table l l' a i
    rw [← hp] at this
    linarith
  have hsum := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul] at hsum
  have local_valuation_transfer_of_variable_family : (∑ i ∈ Finset.range (2 * g + 1), (i : ℝ)) = g * (2 * g + 1) := by
    have h := Finset.sum_range_id_mul_two (2 * g + 1)
    have h' : (∑ i ∈ Finset.range (2 * g + 1), i) = g * (2 * g + 1) := by
      have : (2 * g + 1 - 1) = 2 * g := by omega
      rw [this] at h
      nlinarith
    have h'' := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast at h''
    exact h''
  rw [local_valuation_transfer_of_variable_family, nsmul_eq_mul] at hsum
  simp only [Finset.card_range]
  push_cast at hsum ⊢
  linarith

theorem sta_102 {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {H : ℝ}
    (hS : Sized_1 𝓑 P₀ y 1 H) : Fintype.card 𝓑.sta_100 = 0 := by
  have hm : 𝓑.m = 0 := by have := per_101 hS; omega
  rw [Fintype.card_sigma]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : l = 0 := Fin.ext (by have := l.isLt; simp; omega)
  subst hl
  simp [𝓑.d_zero]

theorem mat_112 {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.sta_100 → poi_100 F K} (hS : Sized_1 𝓑 P₀ y g H) (hq : ∀ j, Int_103 𝓑 y H (q j))
    (a j : 𝓑.sta_100) : ht (monomial_evaluation_matrix 𝓑 q a j) ≤ 2 * (g ^ 3 * H + g * Real.log (g + 1)) := by
  have hH := siz_100 hS
  have hn : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  have hnr : (Fintype.card 𝓑.sta_100 : ℝ) ≤ g := by exact_mod_cast hn
  unfold monomial_evaluation_matrix
  refine (matrix_height_le_entry_sum _ a j).trans ?_
  have h_loc_576 : ∀ i b : 𝓑.sta_100,
      ht ((Matrix.of fun j b => value_1 (q j) (𝓑.s b)) i b) ≤ g * H := by
    intro i b
    simp only [Matrix.of_apply]
    refine (hei_110 (hq i) b).trans ?_
    have hb : (b.2 : ℕ) + 1 ≤ g := by
      have := b.2.isLt
      have := hS.degree_le_card_standard_monomials b.1
      omega
    have hb' : (((b.2 : ℕ) + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_right hb' hH
  have hsum : ∑ i : 𝓑.sta_100, ∑ b : 𝓑.sta_100,
      ht ((Matrix.of fun j b => value_1 (q j) (𝓑.s b)) i b) ≤
        (Fintype.card 𝓑.sta_100 : ℝ) * ((Fintype.card 𝓑.sta_100 : ℝ) * (g * H)) := by
    calc _ ≤ ∑ i : 𝓑.sta_100, ∑ b : 𝓑.sta_100, (g : ℝ) * H :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => h_loc_576 i b
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have h_loc_10879 : (0 : ℝ) ≤ g * H := mul_nonneg (Nat.cast_nonneg _) hH
  have h1 : (Fintype.card 𝓑.sta_100 : ℝ) * ((Fintype.card 𝓑.sta_100 : ℝ) * (g * H)) ≤ g ^ 3 * H := by
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝓑.sta_100 := Nat.cast_nonneg _
    calc _ ≤ (g : ℝ) * ((g : ℝ) * (g * H)) := by gcongr
      _ = _ := by ring
  have exh_100 : Real.log ((Fintype.card 𝓑.sta_100 + 1 : ℕ) : ℝ) ≤ Real.log (g + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hle_124 : 0 ≤ Real.log ((Fintype.card 𝓑.sta_100 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg (Fintype.card 𝓑.sta_100) : (0 : ℝ) ≤ _)])
  have h2 : (Fintype.card 𝓑.sta_100 : ℝ) * Real.log ((Fintype.card 𝓑.sta_100 + 1 : ℕ) : ℝ) ≤
      g * Real.log (g + 1) := by
    gcongr
  linarith

def gen_105 (g : ℕ) (H : ℝ) : ℝ :=
  (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) * H + (2 * g ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2)

theorem val_144 (O : poi_100 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_1 O (f * g) = value_1 O f * value_1 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (scheme_criterion_2 F K).1 O
  have h1 := hφ ⟨f * g, mul_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f * g, mul_mem hf hg⟩ = φ ⟨f, hf⟩ * φ ⟨g, hg⟩ := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem val_112 (O : poi_100 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_1 O (f + g) = value_1 O f + value_1 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (scheme_criterion_2 F K).1 O
  have h1 := hφ ⟨f + g, add_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f + g, add_mem hf hg⟩ = φ ⟨f, hf⟩ + φ ⟨g, hg⟩ := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem val_140 (O : poi_100 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_1 O (f - g) = value_1 O f - value_1 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (scheme_criterion_2 F K).1 O
  have h1 := hφ ⟨f - g, sub_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f - g, sub_mem hf hg⟩ = φ ⟨f, hf⟩ - φ ⟨g, hg⟩ := map_sub φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem value_algebra_map (O : poi_100 F K) (c : F) : value_1 O (algebraMap F K c) = c :=
  ((scheme_criterion_2 F K).1 O).choose_spec.2.1 c

theorem val_152 (O : poi_100 F K) {ι : Type} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ O.1) : value_1 O (∑ i ∈ s, x i) = ∑ i ∈ s, value_1 O (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using value_algebra_map O 0
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ O.1 := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      val_112 O (hx i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem hei_114 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_prod_le s x
  simp only [ht]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hd.le

theorem hei_111 {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.sta_100 → poi_100 F K} (hS : Sized_1 𝓑 P₀ y g H) (hq : ∀ j, Int_103 𝓑 y H (q j))
    (hN : Moc_102 𝓑 q) {c : F} (hc : per_100 𝓑 q c) : ht c ≤ gen_105 g H := by
  have hm := per_101 hS
  have hH := siz_100 hS
  have hg1 : 1 ≤ g := by omega
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have h_loc_23855 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
  have hn : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  set L := Real.log (2 * g + 2) with hL
  have h_lt_325 : 0 ≤ L := Real.log_nonneg (by linarith)
  have exh_100 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * g + 2 → Real.log x ≤ L := by
    intro x hx0 hx
    rcases hx0.eq_or_lt with rfl | hx0
    · simpa using h_lt_325
    · exact Real.log_le_log hx0 hx
  have hlo_111 : ∀ e : ℕ, e ≤ g → Real.log e ≤ L := fun e he =>
    exh_100 e (Nat.cast_nonneg e) (by have : (e : ℝ) ≤ g := by exact_mod_cast he
                                      linarith)
  have h_loc_5194 : Real.log 2 ≤ L := exh_100 2 (by norm_num) (by linarith)
  have log_height_nat_cast_le_finrank_mul : ∀ e : ℕ, e ≤ g → ht ((e : ℕ) : F) ≤ L := by
    intro e he
    have h := height_int_cast_1 (F := F) (e : ℤ)
    rw [Int.cast_natCast] at h
    rw [h]
    apply exh_100 _ (le_trans zero_le_one (le_max_right _ _))
    have : (e : ℝ) ≤ g := by exact_mod_cast he
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact max_le (by linarith) (by linarith)
  have even_theta_relations_of_arithmetic_data : ∀ j, ht (value_1 (q j) 𝓑.t) ≤ H := fun j => ((hq j).2.2 𝓑.t (Or.inl rfl)).2
  have hdiff : ∀ (j : 𝓑.sta_100) (e : ℕ), e ≤ g → ht ((e : F) - value_1 (q j) 𝓑.t) ≤ 2 * L + H := by
    intro j e he
    have h1 := height_sub_le_1 ((e : F)) (value_1 (q j) 𝓑.t)
    have h3 := log_height_nat_cast_le_finrank_mul e he
    have h2 := even_theta_relations_of_arithmetic_data j
    linarith
  have hfin : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α ≤ 2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1 →
      β ≤ 2 * g ^ 3 + g ^ 2 + 2 * g + 3 → α * H + β * L ≤ gen_105 g H := by
    intro α β _ _ hα hβ
    unfold gen_105
    exact add_le_add (mul_le_mul_of_nonneg_right hα hH) (mul_le_mul_of_nonneg_right hβ h_lt_325)
  have hg2 : (0 : ℝ) ≤ g ^ 2 := by positivity
  have hg3 : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ h_loc_23712
  rcases hc with ⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, (⟨j, rfl⟩ | rfl | rfl)⟩
  · rcases hf with rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩
    · refine (even_theta_relations_of_arithmetic_data j).trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.ω l) (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine (hei_110 (hq j) a).trans ?_
      have ha : a.2.1 + 1 ≤ g := by
        have h1 := a.2.isLt
        have h2 := hS.degree_le_card_standard_monomials a.1
        omega
      have h_mem_925 : ((a.2.1 + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast ha
      have := hfin ((a.2.1 + 1 : ℕ) : ℝ) 0 (Nat.cast_nonneg _) le_rfl (by nlinarith) (by nlinarith)
      linarith
    · have lie_bracket_eq_zero_of_ne : e ≤ g := he.trans hn
      by_cases hmem : reduced_period_entry 𝓑 e a b ∈ (q j).1
      · have h_mem_1748 : 𝓑.t ∈ (q j).1 := ((hq j).2.2 _ (Or.inl rfl)).1
        have hme_103 : ∀ l, 𝓑.dual l ∈ (q j).1 := fun l =>
          ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
        have h_loc_4925 : ∀ c : F, algebraMap F K c ∈ (q j).1 := (q j).2.1
        have h_mem_540 : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem (h_loc_4925 _) h_mem_1748
        have hvu : value_1 (q j) (algebraMap F K (e : F) - 𝓑.t) = (e : F) - value_1 (q j) 𝓑.t := by
          rw [val_140 _ (h_loc_4925 _) h_mem_1748, value_algebra_map]
        have h_ne_zero_545 : value_1 (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
          rw [hvu, sub_ne_zero]
          exact (hN.2.1 j e he).symm
        have hu0 : algebraMap F K (e : F) - 𝓑.t ≠ 0 := by
          intro h
          apply h_ne_zero_545
          rw [h]
          simpa using value_algebra_map (q j) 0
        have hnum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            reduced_period_entry 𝓑 e a b * (algebraMap F K (e : F) - 𝓑.t) := by
          unfold reduced_period_entry
          rw [div_mul_cancel₀ _ hu0]
        have h_loc_3486 : value_1 (q j) (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            ∑ l, value_1 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F) := by
          rw [val_152 _ _ _ (fun l _ => mul_mem (hme_103 l) (h_loc_4925 _))]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [val_144 _ (hme_103 l) (h_loc_4925 _), value_algebra_map]
        have com_102 : value_1 (q j) (reduced_period_entry 𝓑 e a b) =
            (∑ l, value_1 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) /
              ((e : F) - value_1 (q j) 𝓑.t) := by
          rw [← hvu, eq_div_iff h_ne_zero_545, ← val_144 _ hmem h_mem_540, ← hnum, h_loc_3486]
        rw [com_102]
        refine (height_div_le_2 _ _).trans ?_
        have hsum := hei_115 (Finset.univ : Finset (Fin (𝓑.m + 1)))
          (fun l => value_1 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F))
        have h_loc_5629 : ∀ l : Fin (𝓑.m + 1), ht (value_1 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by
          intro l
          refine (height_mul_le_2 _ _).trans ?_
          have h1 := ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2
          have h2 := hei_113 hS l b a e
          have h3 := hlo_111 e lie_bracket_eq_zero_of_ne
          have h4 : Real.log (2 * g + 1) ≤ L := exh_100 _ (by positivity) (by linarith)
          have h5 : g * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
            apply mul_le_mul_of_nonneg_left h3; positivity
          linarith
        have h_loc_4651 : ∑ l : Fin (𝓑.m + 1), ht (value_1 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            (𝓑.m + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) := by
          refine (Finset.sum_le_sum fun l _ => h_loc_5629 l).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact le_rfl
        have hcard : Real.log ((Finset.univ : Finset (Fin (𝓑.m + 1))).card) ≤ L := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact exh_100 _ (by positivity) (by push_cast; linarith)
        have hd := hdiff j e lie_bracket_eq_zero_of_ne
        have hinner : 0 ≤ H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by positivity
        have hmul : ((𝓑.m : ℝ) + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) ≤
            g * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) :=
          mul_le_mul_of_nonneg_right h_loc_23855 hinner
        have := hfin (2 * g ^ 2 + 2 * g + 1) (2 * g ^ 3 + g ^ 2 + g + 3) (by positivity)
          (by positivity) (by nlinarith) (by nlinarith)
        nlinarith
      · have h0 : value_1 (q j) (reduced_period_entry 𝓑 e a b) = 0 := by
          simp [value_1, hmem]
        rw [h0, height_zero]
        have := hfin 0 0 le_rfl le_rfl (by nlinarith) (by nlinarith)
        linarith
  · refine (mat_112 hS hq a j).trans ?_
    have h1 : Real.log (g + 1) ≤ L := exh_100 _ (by positivity) (by linarith)
    have h2 : (g : ℝ) * Real.log (g + 1) ≤ g * L := mul_le_mul_of_nonneg_left h1 (by positivity)
    have := hfin (2 * g ^ 3) (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [height_axioms_inv]
    refine (hdiff j e (he.trans hn)).trans ?_
    have := hfin 1 2 zero_le_one zero_le_two (by nlinarith) (by nlinarith)
    linarith
  · refine (hei_114 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.sta_100 : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [height_axioms_inv]
    refine (hei_114 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.sta_100 : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith

end Values

end NumberFieldTower_7
end Corollaries_1.Curves_1
