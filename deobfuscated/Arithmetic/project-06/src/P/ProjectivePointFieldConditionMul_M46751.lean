module
public import P.SquareCornerBounds_M12944
public import P.SemilinearDegreeTransfer_M00670

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial

namespace resultant_valuation_bound_1

private lemma coeff_add' {R : Type} [CommRing R] {c : ℕ} (F G : MvPolynomial (Fin c) R)
    (α : Fin c →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by
  simp

section Small

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {c : ℕ}

private def projective_point_field_condition (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, O.valuation (F.coeff α) < 1

private def Integral (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, F.coeff α ∈ O

private lemma valuation_sum_lt_one_2 {ι : Type} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, O.valuation (f i) < 1) :
    O.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma field_condition_mul {F G : MvPolynomial (Fin c) Ω} (hF : projective_point_field_condition O F) (hG : projective_point_field_condition O G) :
    projective_point_field_condition O (F + G) := fun α => by
  have : (F + G).coeff α = F.coeff α + G.coeff α := by simp
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (hG α)

private lemma valuation_sub_lt_one {F G : MvPolynomial (Fin c) Ω} (hF : projective_point_field_condition O F) (hG : projective_point_field_condition O G) :
    projective_point_field_condition O (F - G) := fun α => by
  have : (F - G).coeff α = F.coeff α + -G.coeff α := by simp [sub_eq_add_neg]
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (by rw [Valuation.map_neg]; exact hG α)

private lemma scale_error_le {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin c) Ω)
    (h : ∀ i ∈ s, projective_point_field_condition O (F i)) : projective_point_field_condition O (∑ i ∈ s, F i) := fun α => by
  rw [coeff_sum]
  exact valuation_sum_lt_one_2 O _ _ fun i hi => h i hi α

private lemma projective_point_field_condition_mul {F G : MvPolynomial (Fin c) Ω} (hF : projective_point_field_condition O F) (hG : Integral O G) :
    projective_point_field_condition O (F * G) := fun α => by
  classical
  rw [coeff_mul]
  refine valuation_sum_lt_one_2 O _ _ fun x _ => ?_
  rw [mul_comm]
  exact valuation_mul_lt_one_of_mem_2 O ((O.valuation_le_one_iff _).2 (hG _)) (hF _)

private lemma integral_adjoin_map (G : MvPolynomial (Fin c) O) : Integral O (map O.subtype G) :=
    fun α => by
  rw [coeff_map]
  exact (G.coeff α).2

private lemma affine_linear_projective_condition (b₀ : Ω) (b : Fin c → Ω) (h₀ : O.valuation b₀ < 1)
    (hb : ∀ j, O.valuation (b j) < 1) : projective_point_field_condition O (affine_linear_polynomial b₀ b) := by
  classical
  refine field_condition_mul O (fun α => ?_) (scale_error_le O _ _ fun j _ α => ?_)
  · rw [coeff_C]
    split_ifs
    · exact h₀
    · simp
  · rw [coeff_C_mul, mul_comm]
    refine valuation_mul_lt_one_of_mem_2 O ?_ (hb j)
    rw [X, coeff_monomial]
    split_ifs <;> simp

private lemma residue_polynomial_eq_zero_1 (G : MvPolynomial (Fin c) O) (h : projective_point_field_condition O (map O.subtype G)) :
    map (IsLocalRing.residue O) G = 0 := by
  ext α
  rw [coeff_map, show (0 : MvPolynomial (Fin c) (IsLocalRing.ResidueField O)).coeff α = 0 by simp]
  have := h α
  rw [coeff_map] at this
  exact (valuation_lt_one_iff_residue_zero O _).1 this

end Small

private lemma exists_bounded_scaled_coeff {Ω : Type} [Field Ω] {c : ℕ} (s : Fin c → Ω) (F : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) :
    (aeval (fun j => C (s j) * X j) F).coeff α = (∏ j, s j ^ α j) * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F (fun β x => ?_) (fun p q hp hq => ?_)
  · have h : aeval (fun j => C (s j) * X j) (monomial β x) = monomial β ((∏ j, s j ^ β j) * x) := by
      rw [aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [← map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hβ
    · subst hβ; rfl
    · simp
  · rw [map_add, coeff_add', coeff_add', hp, hq, mul_add]

private lemma residue_map_sum_relation {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {n c : ℕ}
    (S : Finset (Fin n))
    (j₀ : Fin c) (h_loc_8685 : Fin n → O) (chart_coordinate_criterion finite_maximal_orbit_subsets : Fin n → Fin c → O) (optional_coordinate_type : Fin c → O)
    (h_mem_1570 : map (IsLocalRing.residue O) (∑ l, affine_linear_polynomial 0 (fun j => chart_coordinate_criterion l j * finite_maximal_orbit_subsets l j) *
      ∏ k ∈ Finset.univ.erase l, affine_linear_polynomial (h_loc_8685 k) (chart_coordinate_criterion k)) = 0)
    (hκ : O.valuation (optional_coordinate_type j₀ : Ω) = 1)
    (h_loc_22687 : ∀ l ∈ S, h_loc_8685 l = 1 ∧ ∀ j, O.valuation ((chart_coordinate_criterion l j : Ω) - optional_coordinate_type j) < 1)
    (hTm : ∀ l ∉ S, (h_loc_8685 l = 1 ∧ ¬ ∀ j, O.valuation ((chart_coordinate_criterion l j : Ω) - optional_coordinate_type j) < 1) ∨
      (O.valuation (h_loc_8685 l : Ω) < 1 ∧ ∃ j, chart_coordinate_criterion l j = -1)) :
    O.valuation (∑ l ∈ S, (finite_maximal_orbit_subsets l j₀ : Ω)) < 1 := by
  have hres : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔
      O.valuation ((x : Ω) - y) < 1 := fun x y => by
    rw [← sub_eq_zero, ← map_sub, ← valuation_lt_one_iff_residue_zero]
    exact Iff.rfl
  have hκ' : IsLocalRing.residue O (optional_coordinate_type j₀) ≠ 0 := fun h => by
    have h1 := (valuation_lt_one_iff_residue_zero O _).2 h
    rw [hκ] at h1
    exact lt_irrefl _ h1
  have hS' : ∀ l ∈ S, map (IsLocalRing.residue O) (affine_linear_polynomial (h_loc_8685 l) (chart_coordinate_criterion l)) =
      affine_linear_polynomial 1 (fun j => IsLocalRing.residue O (optional_coordinate_type j)) := fun l hl => by
    rw [map_fraction_generators, (h_loc_22687 l hl).1, map_one]
    congr 1
    funext j
    exact (hres _ _).2 ((h_loc_22687 l hl).2 j)
  have hT' : ∀ l ∉ S, ∃ b₀ b, map (IsLocalRing.residue O) (affine_linear_polynomial (h_loc_8685 l) (chart_coordinate_criterion l)) = affine_linear_polynomial b₀ b ∧
      ¬ ∀ j, b j = b₀ * IsLocalRing.residue O (optional_coordinate_type j) := by
    intro l hl
    refine ⟨IsLocalRing.residue O (h_loc_8685 l), fun j => IsLocalRing.residue O (chart_coordinate_criterion l j), map_fraction_generators _ _ _,
      fun szp_100 => ?_⟩
    rcases hTm l hl with ⟨h1, h2⟩ | ⟨h1, wei_130, h2⟩
    · refine h2 fun j => ?_
      have h3 := szp_100 j
      rw [h1, map_one, one_mul] at h3
      exact (hres _ _).1 h3
    · have h3 := szp_100 wei_130
      rw [(valuation_lt_one_iff_residue_zero O _).1 h1, zero_mul] at h3
      dsimp only at h3
      rw [h2, map_neg, map_one, neg_eq_zero] at h3
      exact one_ne_zero h3
  have hsum : ∑ l, affine_linear_polynomial 0 (fun j => IsLocalRing.residue O (chart_coordinate_criterion l j * finite_maximal_orbit_subsets l j)) *
      ∏ k ∈ Finset.univ.erase l, map (IsLocalRing.residue O) (affine_linear_polynomial (h_loc_8685 k) (chart_coordinate_criterion k)) = 0 := by
    rw [← h_mem_1570, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_prod, map_fraction_generators, map_zero]
  have key := affine_factor_pivot_specialization (fun l => map (IsLocalRing.residue O) (affine_linear_polynomial (h_loc_8685 l) (chart_coordinate_criterion l)))
    (fun l j => IsLocalRing.residue O (chart_coordinate_criterion l j * finite_maximal_orbit_subsets l j)) S _ j₀ hκ' hS' hT' hsum
  have commutator_of_weight_vector : IsLocalRing.residue O (optional_coordinate_type j₀) * IsLocalRing.residue O (∑ l ∈ S, finite_maximal_orbit_subsets l j₀) = 0 := by
    rw [← key, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, (hres _ _).2 ((h_loc_22687 l hl).2 j₀)]
  have h := (valuation_lt_one_iff_residue_zero O _).2 ((mul_eq_zero.1 commutator_of_weight_vector).resolve_left hκ')
  rwa [show ((∑ l ∈ S, finite_maximal_orbit_subsets l j₀ : O) : Ω) = ∑ l ∈ S, (finite_maximal_orbit_subsets l j₀ : Ω) from map_sum O.subtype _ _] at h

section Main

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationUnitChart O N)
  (D : Derivation ℚ Ω Ω)

private lemma valuation_ratio_comparison {n c : ℕ} (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c)
    (S : Finset (Fin n))
    (hp : ∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O)
    (hr : ∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) (hi : O.valuation (p i j₀ / r j₀) = 1)
    (h_loc_19040 : ∀ α, 𝒲.SquareCornerBounds D ((∏ l, (1 - ∑ j, X j * C (p l j)) : MvPolynomial (Fin c) Ω).coeff α))
    (hS : ∀ l, l ∈ S ↔ ∀ j, O.valuation ((p l j - p i j) / r j) < 1) :
    O.valuation (∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1 := by
  classical
  have hr0 : ∀ j, r j ≠ 0 := fun j => ne_zero_of_mem_uicc 𝒲 (hr j).1
  have h_mem_2272 : ∀ j, (r j)⁻¹ ∈ 𝒲.H := fun j => (residue_coordinate_inv 𝒲 (hr j).1).1
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin c → Ω, q = fun l j => p l j * (r j)⁻¹ := ⟨_, rfl⟩
  have hqv : ∀ l j, q l j = p l j * (r j)⁻¹ := fun l j => by rw [hq]
  have h_mem_1918 : ∀ j, q i j ∈ O := fun j => by rw [hqv, ← div_eq_mul_inv]; exact (hr j).2
  have h_mem_18 : ∀ l j, p l j ≠ 0 → q l j ∈ 𝒲.H := fun l j h => by
    rw [hqv]; exact (residue_coordinate_mul 𝒲 ((hp l j).resolve_left h).1 (h_mem_2272 j)).1
  have h_loc_16225 : ∀ l ∈ S, ∀ j, O.valuation (q l j - q i j) < 1 := fun l hl j => by
    have := (hS l).1 hl j
    rwa [div_eq_mul_inv, sub_mul, ← hqv, ← hqv] at this
  have h_mem_2040 : ∀ l ∈ S, ∀ j, q l j ∈ O := fun l hl j => by
    have h1 : q l j - q i j ∈ O := (O.valuation_le_one_iff _).1 (h_loc_16225 l hl j).le
    simpa using O.add_mem _ _ h1 (h_mem_1918 j)
  have homogeneous_pred : ∀ l, ∃ μ : Ω, μ ∈ 𝒲.H ∧ μ⁻¹ ∈ O ∧ (∀ j, q l j * μ⁻¹ ∈ O) ∧
      ((∀ j, q l j ∈ O) → μ = 1) ∧ (μ = 1 ∨ O.valuation μ⁻¹ < 1 ∧ ∃ j, q l j * μ⁻¹ = 1) := by
    intro l
    by_cases h : ∀ j, q l j ∈ O
    · exact ⟨1, (one_mem' 𝒲).1, by simp, fun j => by simpa using h j,
        fun _ => rfl, Or.inl rfl⟩
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨wei_130, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (q l j))
        ⟨j₁, Finset.mem_univ _⟩
      have h1 : 1 < O.valuation (q l j₁) := not_le.1 fun h' => hj₁ ((O.valuation_le_one_iff _).1 h')
      have hgt : 1 < O.valuation (q l wei_130) := lt_of_lt_of_le h1 (hjm j₁ (Finset.mem_univ _))
      have eva_108 : q l wei_130 ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; simp at hgt
      have hp0 : p l wei_130 ≠ 0 := fun h0 => eva_108 (by rw [hqv, h0, zero_mul])
      have hpos : 0 < O.valuation (q l wei_130) := lt_trans zero_lt_one hgt
      refine ⟨q l wei_130, h_mem_18 l wei_130 hp0, (O.valuation_le_one_iff _).1 ?_,
        fun j => (O.valuation_le_one_iff _).1 ?_, fun h' => absurd (h' j₁) hj₁,
        Or.inr ⟨?_, wei_130, mul_inv_cancel₀ eva_108⟩⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      · rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).2 (hjm j (Finset.mem_univ _))
      · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  choose lam h_arg_1434 h_arg_164 h_arg_10957 h_le_5226 h_arg_11360 using homogeneous_pred
  have h_le_6593 : ∀ l, lam l ≠ 0 := fun l => ne_zero_of_mem_uicc 𝒲 (h_arg_1434 l)
  have h_mem_1181 : ∀ l ∈ S, lam l = 1 := fun l hl => h_le_5226 l (h_mem_2040 l hl)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin c → Ω,
      a = fun l j => if p l j = 0 then 0 else D (p l j) / p l j - 𝒲.ch (p l j) := ⟨_, rfl⟩
  have h_mem_745 : ∀ l j, a l j ∈ O := fun l j => by
    rw [ha]
    dsimp only
    split_ifs with h
    · exact O.zero_mem
    · exact sub_mem ((hp l j).resolve_left h).2 (𝒲.integral _ ((hp l j).resolve_left h).1)
  obtain ⟨map_polynomial_family_comp, h_ne_zero_1195⟩ : ∃ map_polynomial_family_comp : Fin n → Fin c → Ω, map_polynomial_family_comp = fun l j => -(q l j * (lam l)⁻¹) := ⟨_, rfl⟩
  have h_loc_22618 : ∀ l j, map_polynomial_family_comp l j = -(q l j * (lam l)⁻¹) := fun l j => by rw [h_ne_zero_1195]
  have h_mem_622 : ∀ l j, map_polynomial_family_comp l j ∈ O := fun l j => by rw [h_loc_22618]; exact O.neg_mem _ (h_arg_10957 l j)
  let Moc_103 : Fin n → MvPolynomial (Fin c) O :=
    fun l => affine_linear_polynomial ⟨(lam l)⁻¹, h_arg_164 l⟩ (fun j => ⟨map_polynomial_family_comp l j, h_mem_622 l j⟩)
  let AnalyticDifferentiation_6 : Fin n → MvPolynomial (Fin c) O :=
    fun l => affine_linear_polynomial 0 (fun j => ⟨map_polynomial_family_comp l j, h_mem_622 l j⟩ * ⟨a l j, h_mem_745 l j⟩)
  have h_loc_5638 : ∀ l, map O.subtype (Moc_103 l) = affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l) := fun l => by
    simp only [Moc_103, map_fraction_generators]; rfl
  have h_loc_6018 : ∀ l, map O.subtype (AnalyticDifferentiation_6 l) = affine_linear_polynomial 0 (fun j => map_polynomial_family_comp l j * a l j) := fun l => by
    simp only [AnalyticDifferentiation_6, map_fraction_generators, map_zero, map_mul]; rfl
  have h_loc_8114 : ∀ s : Finset (Fin n), Integral O (∏ k ∈ s, affine_linear_polynomial (lam k)⁻¹ (map_polynomial_family_comp k)) := fun s => by
    have : ∏ k ∈ s, affine_linear_polynomial (lam k)⁻¹ (map_polynomial_family_comp k) = map O.subtype (∏ k ∈ s, Moc_103 k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => (h_loc_5638 k).symm
    rw [this]; exact integral_adjoin_map O _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin c → Ω, ρ = fun j => D (r j) / r j - 𝒲.ch (r j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Ω, κ = fun l => D (lam l) / lam l - 𝒲.ch (lam l) := ⟨_, rfl⟩
  have hA : ∀ l, projective_point_field_condition O (semilinear_degree_transfer D ρ (affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l)) +
      C (κ l) * affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l) -
      affine_linear_polynomial 0 (fun j => map_polynomial_family_comp l j * a l j)) := by
    intro l
    rw [weighted_derivation_affine, affine_add_smul_sub]
    refine affine_linear_projective_condition O _ _ ?_ fun j => ?_
    · have h_loc_12425 := residue_coordinate_inv 𝒲 (h_arg_1434 l)
      have e : D (lam l)⁻¹ + κ l * (lam l)⁻¹ - 0 = (lam l)⁻¹ * ((-valuation_chart_coordinate 𝒲 (lam l) : O) : Ω) := by
        rw [hκ]
        push_cast
        rw [valuation_coordinate_eq 𝒲 (h_arg_1434 l), Derivation.leibniz_inv, smul_eq_mul]
        field_simp [h_le_6593 l]
        ring
      rw [e]
      refine valuation_mul_lt_one_of_residue 𝒲 (h_arg_164 l) h_loc_12425.1 _ ?_
      rw [map_neg, h_loc_12425.2]
      rfl
    · by_cases h0 : p l j = 0
      · have analytic_polynomial_condition_of_special_linear : map_polynomial_family_comp l j = 0 := by rw [h_loc_22618, hqv, h0]; simp
        simp [analytic_polynomial_condition_of_special_linear]
      · have h_loc_12330 := ((hp l j).resolve_left h0).1
        have h1 := residue_coordinate_mul 𝒲 h_loc_12330 (residue_coordinate_inv 𝒲 (hr j).1).1
        have h2 := residue_coordinate_mul 𝒲 h1.1 (residue_coordinate_inv 𝒲 (h_arg_1434 l)).1
        have h3 := residue_coordinate_mul 𝒲 (residue_coordinate_neg_one 𝒲).1 h2.1
        have hbe : map_polynomial_family_comp l j = -1 * (p l j * (r j)⁻¹ * (lam l)⁻¹) := by rw [h_loc_22618, hqv]; ring
        have h_mem_1670 : map_polynomial_family_comp l j ∈ 𝒲.H ∧
            residue_coordinate 𝒲 (map_polynomial_family_comp l j) =
              residue_coordinate 𝒲 (p l j) - residue_coordinate 𝒲 (r j) - residue_coordinate 𝒲 (lam l) := by
          rw [hbe]
          refine ⟨h3.1, ?_⟩
          rw [h3.2, h2.2, h1.2, (residue_coordinate_neg_one 𝒲).2, (residue_coordinate_inv 𝒲 (hr j).1).2,
            (residue_coordinate_inv 𝒲 (h_arg_1434 l)).2]
          ring
        have e : D (map_polynomial_family_comp l j) + ρ j * map_polynomial_family_comp l j + κ l * map_polynomial_family_comp l j - map_polynomial_family_comp l j * a l j =
            map_polynomial_family_comp l j * ((valuation_chart_coordinate 𝒲 (p l j) - valuation_chart_coordinate 𝒲 (r j) - valuation_chart_coordinate 𝒲 (lam l) : O) : Ω) := by
          push_cast
          rw [valuation_coordinate_eq 𝒲 h_loc_12330, valuation_coordinate_eq 𝒲 (hr j).1, valuation_coordinate_eq 𝒲 (h_arg_1434 l), hbe, hρ, hκ, ha]
          simp only [h0, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
            Derivation.leibniz_inv]
          simp only [smul_eq_mul, map_neg, Derivation.map_one_eq_zero]
          field_simp [h0, hr0 j, h_le_6593 l]
          ring
        rw [e]
        refine valuation_mul_lt_one_of_residue 𝒲 (h_mem_622 l j) h_mem_1670.1 _ ?_
        rw [map_sub, map_sub, h_mem_1670.2]
        rfl
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin c) Ω, P = ∏ l, (1 - ∑ j, X j * C (p l j)) := ⟨_, rfl⟩
  have h_loc_11943 : ∀ l, affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l) =
      C (lam l)⁻¹ * aeval (fun j => C (r j)⁻¹ * X j) (1 - ∑ j, X j * C (p l j)) := by
    intro l
    rw [map_sub, map_one, map_sum, affine_linear_polynomial, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, h_loc_22618, hqv, map_neg]
    ring
  have hQ : ∏ l, affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l) =
      C (∏ l, (lam l)⁻¹) * aeval (fun j => C (r j)⁻¹ * X j) P := by
    rw [hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => h_loc_11943 l
  have hB : projective_point_field_condition O (semilinear_degree_transfer D ρ (∏ l, affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l)) +
      C (∑ l, κ l) * ∏ l, affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l)) := by
    intro α
    have h_mem_1318 := h_loc_8114 Finset.univ α
    have hcoeff : (∏ l, affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l)).coeff α =
        (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) := by
      rw [hQ, coeff_C_mul, exists_bounded_scaled_coeff]
    rw [coeff_add', coeff_semilinear_degree_transfer, coeff_C_mul, hcoeff]
    rw [hcoeff] at h_mem_1318
    have hnα := h_loc_19040 α
    rw [← hP] at hnα
    rcases hnα with he | ⟨heH, h_arg_144⟩
    · rw [he]; simp
    have hu := residue_coordinate_prod 𝒲 Finset.univ (fun l => (lam l)⁻¹) fun l _ => (residue_coordinate_inv 𝒲 (h_arg_1434 l)).1
    have hs := residue_coordinate_prod 𝒲 Finset.univ (fun j => (r j)⁻¹ ^ α j)
      fun j _ => (residue_coordinate_pow 𝒲 (h_mem_2272 j) _).1
    have lie_weight_generator := residue_coordinate_mul 𝒲 hs.1 heH
    have hc := residue_coordinate_mul 𝒲 hu.1 lie_weight_generator.1
    have hu0 := ne_zero_of_mem_uicc 𝒲 hu.1
    have hs0 := ne_zero_of_mem_uicc 𝒲 hs.1
    have he0 := ne_zero_of_mem_uicc 𝒲 heH
    have hc0 := ne_zero_of_mem_uicc 𝒲 hc.1
    have h_loc_14607 : D (∏ l, (lam l)⁻¹) / ∏ l, (lam l)⁻¹ = -∑ l, D (lam l) / lam l := by
      rw [log_deriv_prod D _ _ fun l _ => inv_ne_zero (h_le_6593 l), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => log_deriv_inv_8 D (h_le_6593 l)
    have hDs : D (∏ j, (r j)⁻¹ ^ α j) / ∏ j, (r j)⁻¹ ^ α j =
        -∑ j, (α j : Ω) * (D (r j) / r j) := by
      rw [log_deriv_prod D _ _ fun j _ => pow_ne_zero _ (inv_ne_zero (hr0 j)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [log_derivative_pow_1 D (inv_ne_zero (hr0 j)), log_deriv_inv_8 D (hr0 j)]
      ring
    have h_loc_1476 := derivation_mul_div_mul D hu0 (mul_ne_zero hs0 he0)
    rw [derivation_mul_div_mul D hs0 he0, h_loc_14607, hDs] at h_loc_1476
    set cc := (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) with hcc
    have h_loc_9491 : D cc = cc * (-∑ l, D (lam l) / lam l + (-∑ j, (α j : Ω) * (D (r j) / r j) +
        D (P.coeff α) / P.coeff α)) := by
      rw [← h_loc_1476]; field_simp
    have hwt : monomial_weight_of_variable_weights ρ α = ∑ j, (α j : Ω) * (D (r j) / r j) - ∑ j, (α j : Ω) * 𝒲.ch (r j) := by
      simp only [monomial_weight_of_variable_weights, hρ, mul_sub, Finset.sum_sub_distrib]
    have hκs : ∑ l, κ l = ∑ l, D (lam l) / lam l - ∑ l, 𝒲.ch (lam l) := by
      simp only [hκ, Finset.sum_sub_distrib]
    let witt_lift_compatibility_1 : O := valuation_chart_coordinate 𝒲 (P.coeff α) - ∑ j, (α j : O) * valuation_chart_coordinate 𝒲 (r j) - ∑ l, valuation_chart_coordinate 𝒲 (lam l)
    have h_loc_3358 : (witt_lift_compatibility_1 : Ω) = 𝒲.ch (P.coeff α) - ∑ j, (α j : Ω) * 𝒲.ch (r j) - ∑ l, 𝒲.ch (lam l) := by
      simp only [witt_lift_compatibility_1]
      push_cast
      rw [valuation_coordinate_eq 𝒲 heH]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [valuation_coordinate_eq 𝒲 (hr j).1]
      · exact Finset.sum_congr rfl fun l _ => valuation_coordinate_eq 𝒲 (h_arg_1434 l)
    have e : D cc + monomial_weight_of_variable_weights ρ α * cc + (∑ l, κ l) * cc =
        cc * (D (P.coeff α) / P.coeff α - 𝒲.ch (P.coeff α)) + cc * witt_lift_compatibility_1 := by
      rw [h_loc_9491, hwt, hκs, h_loc_3358]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem_2 O ((O.valuation_le_one_iff _).2 h_mem_1318) h_arg_144) ?_
    refine valuation_mul_lt_one_of_residue 𝒲 h_mem_1318 hc.1 witt_lift_compatibility_1 ?_
    rw [hc.2, lie_weight_generator.2, hu.2, hs.2]
    simp only [witt_lift_compatibility_1, map_sub, map_sum, map_mul, map_natCast]
    have h1 : ∑ l, residue_coordinate 𝒲 (lam l)⁻¹ = -∑ l, residue_coordinate 𝒲 (lam l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (residue_coordinate_inv 𝒲 (h_arg_1434 l)).2
    have h2 : ∑ j, residue_coordinate 𝒲 ((r j)⁻¹ ^ α j) =
        -∑ j, (α j : IsLocalRing.ResidueField O) * residue_coordinate 𝒲 (r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(residue_coordinate_pow 𝒲 (h_mem_2272 j) _).2, (residue_coordinate_inv 𝒲 (hr j).1).2]
      ring
    rw [h1, h2]
    simp only [residue_coordinate]
    ring
  have hF : projective_point_field_condition O (∑ l, affine_linear_polynomial 0 (fun j => map_polynomial_family_comp l j * a l j) *
      ∏ k ∈ Finset.univ.erase l, affine_linear_polynomial (lam k)⁻¹ (map_polynomial_family_comp k)) := by
    have h_loc_24900 := weighted_derivation_prod D ρ Finset.univ (fun l => affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l))
    have h_loc_23327 : C (∑ l, κ l) * ∏ l, affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l) =
        ∑ l, (C (κ l) * affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l)) *
        ∏ k ∈ Finset.univ.erase l, affine_linear_polynomial (lam k)⁻¹ (map_polynomial_family_comp k) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun k => affine_linear_polynomial (lam k)⁻¹ (map_polynomial_family_comp k))
          (Finset.mem_univ l)]
    have e : ∑ l, affine_linear_polynomial 0 (fun j => map_polynomial_family_comp l j * a l j) *
        ∏ k ∈ Finset.univ.erase l, affine_linear_polynomial (lam k)⁻¹ (map_polynomial_family_comp k) =
        (semilinear_degree_transfer D ρ (∏ l, affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l)) + C (∑ l, κ l) * ∏ l, affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l)) -
        ∑ l, (semilinear_degree_transfer D ρ (affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l)) + C (κ l) * affine_linear_polynomial (lam l)⁻¹ (map_polynomial_family_comp l) -
          affine_linear_polynomial 0 (fun j => map_polynomial_family_comp l j * a l j)) *
            ∏ k ∈ Finset.univ.erase l, affine_linear_polynomial (lam k)⁻¹ (map_polynomial_family_comp k) := by
      rw [h_loc_24900, h_loc_23327, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact valuation_sub_lt_one O hB (scale_error_le O _ _ fun l _ => projective_point_field_condition_mul O (hA l) (h_loc_8114 _))
  have h_mem_1570 : map (IsLocalRing.residue O) (∑ l, AnalyticDifferentiation_6 l * ∏ k ∈ Finset.univ.erase l, Moc_103 k) = 0 := by
    refine residue_polynomial_eq_zero_1 O _ ?_
    have : map O.subtype (∑ l, AnalyticDifferentiation_6 l * ∏ k ∈ Finset.univ.erase l, Moc_103 k) =
        ∑ l, affine_linear_polynomial 0 (fun j => map_polynomial_family_comp l j * a l j) *
          ∏ k ∈ Finset.univ.erase l, affine_linear_polynomial (lam k)⁻¹ (map_polynomial_family_comp k) := by
      simp only [map_sum, map_mul, map_prod, h_loc_5638, h_loc_6018]
    rw [this]
    exact hF
  have hfin := residue_map_sum_relation S j₀ (fun l => ⟨(lam l)⁻¹, h_arg_164 l⟩) (fun l j => ⟨map_polynomial_family_comp l j, h_mem_622 l j⟩)
    (fun l j => ⟨a l j, h_mem_745 l j⟩) (fun j => ⟨-(q i j), O.neg_mem _ (h_mem_1918 j)⟩) h_mem_1570 ?_ ?_ ?_
  · have e : ∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀)) = ∑ l ∈ S, a l j₀ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hp0 : p l j₀ ≠ 0 := by
        intro h0
        have h1 := h_loc_16225 l hl j₀
        rw [hqv l j₀, h0, zero_mul, zero_sub, Valuation.map_neg, hqv, ← div_eq_mul_inv, hi] at h1
        exact lt_irrefl _ h1
      rw [ha]
      simp only [hp0, ↓reduceIte]
    rw [e]
    exact hfin
  · change O.valuation (-(q i j₀)) = 1
    rw [Valuation.map_neg, hqv, ← div_eq_mul_inv, hi]
  · intro l hl
    refine ⟨Subtype.ext (by simp [h_mem_1181 l hl]), fun j => ?_⟩
    change O.valuation (map_polynomial_family_comp l j - -(q i j)) < 1
    rw [h_loc_22618, h_mem_1181 l hl, inv_one, mul_one, show -q l j - -q i j = -(q l j - q i j) by ring,
      Valuation.map_neg]
    exact h_loc_16225 l hl j
  · intro l hl
    rcases h_arg_11360 l with h1 | ⟨eval2_smul_of_is_homogeneous, wei_130, hjm⟩
    · left
      refine ⟨Subtype.ext (by simp [h1]), fun szp_100 => hl ((hS l).2 fun j => ?_)⟩
      have h2 := szp_100 j
      change O.valuation (map_polynomial_family_comp l j - -(q i j)) < 1 at h2
      rw [h_loc_22618, h1, inv_one, mul_one, hqv, hqv,
        show -(p l j * (r j)⁻¹) - -(p i j * (r j)⁻¹) = -((p l j - p i j) / r j) by ring,
        Valuation.map_neg] at h2
      exact h2
    · right
      exact ⟨eval2_smul_of_is_homogeneous, wei_130, Subtype.ext (by change map_polynomial_family_comp l wei_130 = -1; rw [h_loc_22618, hjm])⟩

end Main

end resultant_valuation_bound_1

open resultant_valuation_bound_1 in
theorem integral_polynomial_valuation : resultant_valuation_bound_1 := by
  intro _ Ω _ _ _ O N n c 𝒲 D p r i j₀ hp hr hi h_loc_19040
  exact valuation_ratio_comparison 𝒲 D p r i j₀ _ hp hr hi h_loc_19040 fun l => by simp

end w_arith.V.number_field_polynomial_2
