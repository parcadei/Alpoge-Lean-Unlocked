module
public import P.AevalSmulOfIsHomogeneous_M92958
public import P.HomogeneousThetaCoordinateProducts_M86623
public import P.ExistsAlgebraicallyClosedLift_M63108
public import P.DimensionDegreeBound_M10191
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
open NumberField MvPolynomial subfield_comparison

section Sized
variable {k : Type} [Field k] {n : ℕ} {θ : k}

private theorem sized_mono {a b : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized_1 a θ p) (hab : a ≤ b) :
    Sized_1 b θ p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a b q q).1 hab hq, rfl⟩

private theorem variable_sized (θ : k) (j : Fin (n + 1)) : Sized_1 1 θ (X j : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, -, hX, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Option (Fin (n + 1))) (Option (Fin (n + 1))) 1 1 0 0
  exact ⟨X (some j), hX _, by simp [GeneratedCotangent_1.specialise_1]⟩

private theorem sized_zero (a : ℕ) : Sized_1 a θ (0 : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, h0, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a a 0 0
  exact ⟨0, h0, by simp [GeneratedCotangent_1.specialise_1]⟩

private theorem sized_mul {a b : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized_1 a θ p) (h' : Sized_1 b θ p') :
    Sized_1 (a + b) θ (p * p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ (Option (Fin (n + 1))) a b q q'
  exact ⟨q * q', hm hq hq', by simp [GeneratedCotangent_1.specialise_1]⟩

private theorem sized_pow {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized_1 a θ p) (e : ℕ) :
    Sized_1 (e * a) θ (p ^ e) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ (Option (Fin (n + 1))) a a q q
  exact ⟨q ^ e, hp hq e, by simp [GeneratedCotangent_1.specialise_1]⟩

private theorem sized_neg {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized_1 a θ p) : Sized_1 a θ (-p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, hn, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ (Option (Fin (n + 1))) a a q q
  exact ⟨-q, hn hq, by simp [GeneratedCotangent_1.specialise_1]⟩

private theorem sized_add {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized_1 a θ p) (h' : Sized_1 a θ p') :
    Sized_1 (a + 1) θ (p + p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, ha, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ (Option (Fin (n + 1))) a a q q'
  exact ⟨q + q', ha hq hq', by simp [GeneratedCotangent_1.specialise_1]⟩

private theorem sized_sub {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized_1 a θ p) (h' : Sized_1 a θ p') :
    Sized_1 (a + 1) θ (p - p') := by
  rw [sub_eq_add_neg]
  exact sized_add h (sized_neg h')

private theorem sized_sum_univ {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, Sized_1 a θ (f i)) : Sized_1 (a + Fintype.card β) θ (∑ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∑ i, q i, (hs Finset.univ q fun i _ => hq i).1, ?_⟩
  simp only [GeneratedCotangent_1.specialise_1] at hqs ⊢
  simp [hqs]

private theorem sized_prod_finset {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, Sized_1 a θ (f i)) : Sized_1 (Fintype.card β * a) θ (∏ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∏ i, q i, (hs Finset.univ q fun i _ => hq i).2, ?_⟩
  simp only [GeneratedCotangent_1.specialise_1] at hqs ⊢
  simp [hqs]

private theorem specialise_rename {m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (q : MvPolynomial (Option (Fin (n + 1))) ℤ) :
    GeneratedCotangent_1.specialise_1 θ (rename (Option.map f) q) = rename f (GeneratedCotangent_1.specialise_1 θ q) := by
  simp only [GeneratedCotangent_1.specialise_1]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => rcases o with _ | j <;> simp [hp]

private theorem sized_rename_1 {m a : ℕ} (f : Fin (n + 1) → Fin (m + 1)) {p : MvPolynomial (Fin (n + 1)) k}
    (h : Sized_1 a θ p) : Sized_1 a θ (rename f p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hr, -⟩ :=
    w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Option (Fin (n + 1))) (Option (Fin (m + 1))) a a q q
  exact ⟨rename (Option.map f) q, hr hq _, specialise_rename f q⟩

end Sized

private theorem exponent_le_of_total_degree {r g : ℕ} {F : Type} [CommSemiring F] {p : MvPolynomial (Fin (r + 1)) F}
    (hp : p.totalDegree ≤ g) {α : Fin (r + 1) →₀ ℕ} (hα : α ∈ p.support) (m : Fin (r + 1)) : α m ≤ g := by
  refine le_trans ?_ ((le_totalDegree hα).trans hp)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

private theorem card_support_le_of_homogeneous {r g : ℕ} {F : Type} [CommSemiring F] (p : MvPolynomial (Fin (r + 1)) F)
    (hp : p.totalDegree ≤ g) : p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ m, α m ≤ g := fun α hα m => exponent_le_of_total_degree hp hα m
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α m => ⟨min (α m) g, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext m
        have := congrFun hab m
        simp only [Fin.mk.injEq, min_eq_left (hle a ha m), min_eq_left (hle b hb m)] at this
        exact this
    _ = (g + 1) ^ (r + 1) := by simp

variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

private theorem card_polynomial_family_le {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hr : r + 1 ≤ g) (exists_weighted_homogeneous_monic_relation : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (polynomial_family_space σ) ≤ g * (g + 1) ^ g := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)
      ≤ ∑ _i : ι', (g + 1) ^ g := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_coe]
        exact (Finset.card_filter_le _ _).trans ((card_support_le_of_homogeneous _ (exists_weighted_homogeneous_monic_relation i)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hr))
    _ ≤ g * (g + 1) ^ g := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard

private theorem algebraic_dependence_over_adjoin {g T : ℕ} (hg : 1 ≤ g) (hT : T ≤ g * (g + 1) ^ g) :
    ∃ Q, g ≤ Q ∧ T ≤ Q ∧ (g + 1) ^ g ≤ Q ∧ 1 ≤ Q ∧ 34 * Q ^ 4 ≤ dimension_degree_bound g := by
  have hP : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨(g + 2) ^ (g + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · exact Nat.one_le_pow _ _ (by omega)
  · have neg_three_quarters_lt_im : 34 ≤ (g + 2) ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 12)
    have : dimension_degree_bound g = (g + 2) ^ 12 * ((g + 2) ^ (g + 1)) ^ 4 := by
      unfold dimension_degree_bound; rw [← pow_mul, ← pow_add]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_right _ neg_three_quarters_lt_im

theorem card_polynomial_family_le_2 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g) (hr : r + 1 ≤ g)
    (exists_weighted_homogeneous_monic_relation : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (polynomial_family_space σ) ≤ dimension_degree_bound g := by
  obtain ⟨Q, -, hT, -, hQ, h⟩ := algebraic_dependence_over_adjoin (by omega) (card_polynomial_family_le hcard hr exists_weighted_homogeneous_monic_relation)
  nlinarith [Nat.one_le_pow 4 Q hQ, pow_le_pow_left₀ (Nat.zero_le _) hQ 3]

theorem effective_coset_of_degree_bound [NumberField k] {g : ℕ} {θ : k} [Fintype ι] {ω : HomogeneousCoefficientSystem ρ} (h : effective_coset_condition_1 g θ ρ ω)
    {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (exists_weighted_homogeneous_monic_relation : ∀ i, (σ i).totalDegree ≤ g) :
    effective_coset_condition_1 (dimension_degree_bound g) θ (Sum.elim (eqns ρ) (theta_coordinate_products k σ)) (exists_algebraically_closed_lift (transport_coefficient_system (polynomial_family_space σ) ω) (theta_coordinate_products k σ)) := by
  obtain ⟨h1, ⟨μ, hμ, h_loc_15469, h_arg_11062⟩, hι, hr, hM, hg, hρ, hc⟩ := h
  obtain ⟨Q, h_loc_7537, h_mem_229, hPQ, h_loc_3705, hQ⟩ := algebraic_dependence_over_adjoin (by omega) (card_polynomial_family_le hcard hr exists_weighted_homogeneous_monic_relation)
  have h_loc_969 : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ h_loc_3705
  have h_le_8379 : Q * Q ≤ Q ^ 4 := by
    rw [show Q ^ 4 = Q * Q * (Q * Q) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h_loc_3705 h_loc_3705)
  have h_le_6608 : 34 ≤ dimension_degree_bound g := by linarith only [hQ, h_le_8379, h_loc_969, h_loc_3705]
  have constantH_1 : g ≤ dimension_degree_bound g := by linarith only [hQ, h_le_8379, h_loc_969, h_loc_7537]
  have hN : (r + 1) * (Fintype.card (polynomial_family_space σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨h1, ⟨μ, hμ, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 Unit Unit g _ μ μ).1 constantH_1 h_loc_15469, h_arg_11062⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have hNN := Nat.mul_le_mul hN hN
    have h2 : Fintype.card ι * (Fintype.card (polynomial_family_space σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (r + 1) * (Fintype.card (polynomial_family_space σ) * 3) ≤ Q * (3 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (r + 1) * Fintype.card ι' ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    linarith only [hNN, h2, h3, h4, h_le_8379, hQ]
  · rw [dim, Nat.sub_add_cancel Fintype.card_pos]
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith only [hN, h_le_8379, hQ]
  · show ω.M + 1 ≤ dimension_degree_bound g
    omega
  · show ω.g + Fintype.card (polynomial_family_space σ × Fin 2) ≤ dimension_degree_bound g
    rw [Fintype.card_prod, Fintype.card_fin]
    linarith only [hg, h_loc_7537, h_mem_229, h_loc_969, h_le_8379, hQ]
  · rintro ((⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩) | p)
    · exact sized_mono (sized_sub (sized_mul (variable_sized θ _) (variable_sized θ _)) (sized_mul (variable_sized θ _) (variable_sized θ _)))
        (by omega)
    · exact sized_mono (sized_rename_1 _ (hρ i)) constantH_1
    · refine sized_mono (?_ : Sized_1 3 θ (rational_shadow_estimate (k := k) l s t)) (by omega)
      fin_cases t
      · show Sized_1 3 θ (Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact sized_sub (sized_mul (variable_sized θ _) (variable_sized θ _)) (sized_mono (sized_pow (variable_sized θ _) 2) (by norm_num))
      · show Sized_1 3 θ (Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none) : MvPolynomial _ k)
        exact sized_sub (sized_add (variable_sized θ _) (variable_sized θ _)) (sized_mono (variable_sized θ _) (by norm_num))
      · show Sized_1 3 θ (Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact sized_sub (sized_mul (variable_sized θ _) (variable_sized θ _)) (sized_mono (sized_pow (variable_sized θ _) 2) (by norm_num))
    · show Sized_1 _ θ (theta_coordinate_products k σ p)
      rw [theta_coordinate_products, ← Finset.sum_coe_sort]
      refine sized_mono (sized_sum_univ fun α => sized_mul (variable_sized θ _)
        (sized_prod_finset fun m => sized_mono (b := g) (sized_pow (variable_sized θ _) _) ?_)) ?_
      · rw [mul_one]
        exact exponent_le_of_total_degree (exists_weighted_homogeneous_monic_relation p.2) α.2 m
      · rw [Fintype.card_coe, Fintype.card_fin]
        have hs := card_support_le_of_homogeneous (σ p.2) (exists_weighted_homogeneous_monic_relation p.2)
        have hs' : (g + 1) ^ (r + 1) ≤ Q := (Nat.pow_le_pow_right (by omega) hr).trans hPQ
        have h_loc_21209 : (r + 1) * g ≤ Q * Q := Nat.mul_le_mul (by omega) h_loc_7537
        linarith only [hs, hs', h_loc_21209, h_loc_969, h_le_8379, hQ, h_loc_3705]
  · intro a j j'
    show Sized_1 _ θ (coeff (S := polynomial_family_space σ) ω a j j')
    unfold coeff
    split
    · unfold column_relation_polynomial
      split_ifs
      · exact sized_mono (sized_mul (variable_sized θ _) (sized_rename_1 _ (hc _ _ _))) (by omega)
      · exact sized_zero _
    · unfold column_constraint_polynomial
      split_ifs
      · exact sized_mono (sized_neg (sized_pow (variable_sized θ _) _)) (by omega)
      · exact sized_mono (sized_mul (sized_pow (variable_sized θ _) _) (variable_sized θ _)) (by omega)
      · exact sized_mono (sized_pow (variable_sized θ _) _) (by omega)
      · exact sized_zero _

end Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
