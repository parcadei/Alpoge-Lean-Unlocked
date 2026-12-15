import P.PolynomialSpecializationProperty_M84950
import P.RationalShadowEstimate_M08536

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.polynomial_specialization_property
open w_arith w_arith.V MvPolynomial w_arith.V.EffectiveForm_1

def iterated_valuation_index_bound (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j + 1 => valuation_index_bound A (iterated_valuation_index_bound A j) + 2

def iterate_double_add_two_pow (m c : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | r + 1 => (2 * iterate_double_add_two_pow m c r + 2) ^ c

theorem add_three_le_valuation_index_bound (A L : ℕ) : L + 3 ≤ valuation_index_bound A L := by
  unfold valuation_index_bound NumberFieldPolynomials_7.dedekind_domain_field_condition_2.polynomial_degree_bound_3
  have h : 0 < 10 ^ 12 * (2 ^ (4 * A + 4) + 1) ^ 3 * 1 := by positivity
  calc L + 3 = 1 * (L + 2 + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem valuation_index_bound_le (A L : ℕ) : valuation_index_bound A L + 5 ≤ 2 ^ (12 * A + 56) * (L + 3) := by
  unfold valuation_index_bound NumberFieldPolynomials_7.dedekind_domain_field_condition_2.polynomial_degree_bound_3
  have e : 2 ^ (12 * A + 56) = 17592186044416 * (2 ^ (4 * A + 4)) ^ 3 := by
    rw [← pow_mul, show (17592186044416 : ℕ) = 2 ^ 44 by norm_num, ← pow_add]
    congr 1
    ring
  rw [e]
  have hP : 1 ≤ 2 ^ (4 * A + 4) := Nat.one_le_two_pow
  generalize 2 ^ (4 * A + 4) = P at hP ⊢
  have h1 : (P + 1) ^ 3 ≤ 8 * P ^ 3 :=
    calc (P + 1) ^ 3 ≤ (2 * P) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * P ^ 3 := by ring
  have h2 : 0 < P ^ 3 * (L + 3) := Nat.mul_pos (pow_pos hP 3) (Nat.succ_pos _)
  have h3 : 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) ≤ 8000000000000 * (P ^ 3 * (L + 3)) := by
    have h := Nat.mul_le_mul_right (L + 3) (Nat.mul_le_mul_left (10 ^ 12) h1)
    calc _ = 10 ^ 12 * (P + 1) ^ 3 * (L + 3) := by ring
      _ ≤ 10 ^ 12 * (8 * P ^ 3) * (L + 3) := h
      _ = _ := by ring
  have h4 : 17592186044416 * P ^ 3 * (L + 3) = 17592186044416 * (P ^ 3 * (L + 3)) := by ring
  rw [h4]
  generalize 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) = U at h3 ⊢
  generalize P ^ 3 * (L + 3) = Q at h2 h3 ⊢
  omega

theorem iterated_bound_add_three_le_succ (A j : ℕ) : iterated_valuation_index_bound A j + 3 ≤ iterated_valuation_index_bound A (j + 1) := by
  have h := add_three_le_valuation_index_bound A (iterated_valuation_index_bound A j)
  simp only [iterated_valuation_index_bound]
  omega

theorem iterated_bound_monotone (A : ℕ) : Monotone (iterated_valuation_index_bound A) :=
  monotone_nat_of_le_succ fun j => by have := iterated_bound_add_three_le_succ A j; omega

theorem le_iterated_polynomial_bound (A j : ℕ) : A ≤ iterated_valuation_index_bound A j := iterated_bound_monotone A (Nat.zero_le j)

theorem iterated_polynomial_bound_le (A j : ℕ) : iterated_valuation_index_bound A j + 3 ≤ 2 ^ ((12 * A + 56) * j) * (A + 3) := by
  induction j with
  | zero => simp [iterated_valuation_index_bound]
  | succ j ih =>
    calc iterated_valuation_index_bound A (j + 1) + 3 = valuation_index_bound A (iterated_valuation_index_bound A j) + 5 := by simp only [iterated_valuation_index_bound]
      _ ≤ 2 ^ (12 * A + 56) * (iterated_valuation_index_bound A j + 3) := valuation_index_bound_le A        _
      _ ≤ 2 ^ (12 * A + 56) * (2 ^ ((12 * A + 56) * j) * (A + 3)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem iterated_polynomial_bound_le_exp (A : ℕ) : iterated_valuation_index_bound A A + A + 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
  have h1 := iterated_polynomial_bound_le A A
  have h2 : A + 2 < 2 ^ (A + 2) := Nat.lt_two_pow_self
  have h3 : A < 2 ^ A := Nat.lt_two_pow_self
  have h4 : 2 ^ A ≤ 2 ^ ((12 * A + 56) * A + A + 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h5 : 2 ^ ((12 * A + 56) * A) * (A + 3) ≤ 2 ^ ((12 * A + 56) * A + A + 2) := by
    rw [add_assoc, pow_add]
    exact Nat.mul_le_mul_left _ h2
  have abv_100 : 2 ^ ((12 * A + 56) * A + A + 2) * 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have h7 := h1.trans h5
  clear h1 h5
  generalize 2 ^ ((12 * A + 56) * A + A + 2) = P at h4 abv_100 h7
  generalize 2 ^ (100 * (A + 1) ^ 2) = Q at abv_100
  generalize 2 ^ A = R at h3 h4
  omega

theorem recursive_polynomial_step_bound (m c : ℕ) (hc : c ≠ 0) : ∀ r, m < iterate_double_add_two_pow m c r
  | 0 => Nat.lt_succ_self m
  | r + 1 => (recursive_polynomial_step_bound m c hc r).trans_le
      ((by omega : iterate_double_add_two_pow m c r ≤ 2 * iterate_double_add_two_pow m c r + 2).trans (Nat.le_self_pow hc _))

theorem mul_four_le_mul_of_zero_or_le (q c : ℕ) (hc : 2 ≤ c) : 4 * q ≤ (2 * q + 2) ^ c :=
  calc 4 * q ≤ (2 * q + 2) ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem recursive_polynomial_bound_le_pow (m c : ℕ) (hc : 1 ≤ c) : ∀ r, iterate_double_add_two_pow m c r + 1 ≤
    (m + 2) ^ (3 * c) ^ r
  | 0 => by
    show m + 1 + 1 ≤ (m + 2) ^ (3 * c) ^ 0
    rw [pow_zero, pow_one]
  | r + 1 => by
    have ih := recursive_polynomial_bound_le_pow m c hc r
    have e1 : 1 ≤ (3 * c) ^ r := Nat.one_le_pow _ _ (by omega)
    have hY : 2 ≤ m + 2 := by omega
    show (2 * iterate_double_add_two_pow m c r + 2) ^ c + 1 ≤ _
    rw [pow_succ (3 * c) r]
    generalize iterate_double_add_two_pow m c r = q at ih
    generalize (3 * c) ^ r = e at ih e1
    generalize m + 2 = Y at hY ih
    have a : 2 * q + 2 ≤ Y ^ (e + 1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (Y ^ e) hY
      omega
    have b : (2 * q + 2) ^ c ≤ Y ^ ((e + 1) * c) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left a c
    have p : 1 ≤ (2 * q + 2) ^ c := Nat.one_le_pow _ _ (by omega)
    have d : 2 * Y ^ ((e + 1) * c) ≤ Y ^ ((e + 1) * c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hY
    have f : Y ^ ((e + 1) * c + 1) ≤ Y ^ (e * (3 * c)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

theorem scaled_double_exp_pow_le_height (A : ℕ) : (3 * 2 ^ 2 ^ iterated_valuation_index_bound A A) ^ A ≤ polynomial_height_index A := by
  have hL := iterated_polynomial_bound_le_exp A
  have e : polynomial_height_index A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize iterated_valuation_index_bound A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  have h1 : 3 * 2 ^ 2 ^ L ≤ 2 ^ (2 ^ L + 2) := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h2 : (2 ^ L + 2) * A ≤ 2 ^ (L + 2 + A) := by
    rw [pow_add, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have h := Nat.one_le_two_pow (n := L)
    have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    generalize 2 ^ L = P at h
    generalize 2 ^ A = Q at hA
    nlinarith [Nat.mul_le_mul (show P + 2 ≤ 4 * P by omega) hA]
  have h3 : L + 2 + A ≤ 2 ^ N := by omega
  calc (3 * 2 ^ 2 ^ L) ^ A ≤ (2 ^ (2 ^ L + 2)) ^ A := Nat.pow_le_pow_left h1 A
    _ = 2 ^ ((2 ^ L + 2) * A) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 2 + A) := Nat.pow_le_pow_right two_pos h2
    _ ≤ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h3)

theorem double_exp_le_height (A : ℕ) : 2 ^ 2 ^ iterated_valuation_index_bound A A ≤ polynomial_height_index A := by
  have hL := iterated_polynomial_bound_le_exp A
  have e : polynomial_height_index A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize iterated_valuation_index_bound A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem double_exp_mul_add_sq_le {F s : ℕ} (hs : s ≤ F) : (2 ^ 2 ^ F * s + 1 + 1) ^ 2 ≤ 2 ^ 2 ^ (F + 2) := by
  have h1 : s + 2 ≤ 2 ^ 2 ^ F := by
    have a : F < 2 ^ F := Nat.lt_two_pow_self
    have b : 2 ^ F < 2 ^ 2 ^ F := Nat.lt_two_pow_self
    omega
  have e : (2 ^ 2 ^ F * 2 ^ 2 ^ F) ^ 2 = 2 ^ 2 ^ (F + 2) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    rw [pow_add 2 F 2]
    ring
  rw [← e]
  have hK : 1 ≤ 2 ^ 2 ^ F := Nat.one_le_two_pow
  generalize 2 ^ 2 ^ F = K at h1 hK
  exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left K h1]) 2

theorem projective_point_field_condition_mono_1 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : IntegralPolynomialModel.projective_point_field_condition X b P)
    (hX : 1 ≤ X)
    (h_loc_12064 : X ≤ X') (hb : b ≤ b') : IntegralPolynomialModel.projective_point_field_condition X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_loc_12064 b'))⟩

theorem mul_108 {X b : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ}
    (h : IntegralPolynomialModel.projective_point_field_condition X b P) : IntegralPolynomialModel.projective_point_field_condition X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have e : coefficient_height (rename f P) = coefficient_height P := by
    unfold coefficient_height
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h =>
        Finsupp.mapDomain_injective hf h]
    exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
  exact (show IntegralPolynomialModel.coefficient_height (rename f P) = IntegralPolynomialModel.coefficient_height P from e) ▸ h.2

theorem arithmetic_tuple_bound_mono {X b b' s : ℕ} {u : Fin s → ℚ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : IntegralPolynomialModel.bounded_field_coordinates X b u) : IntegralPolynomialModel.bounded_field_coordinates X b' u := by
  obtain ⟨H, H0, hH, he⟩ := h
  exact ⟨H, H0, projective_point_field_condition_mono_1 hH hX le_rfl hb, he⟩

def exists_weighted_enumeration {ι : Type} (T : Finset ι) : Fin T.card ↪ ι :=
  T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem weighted_enumeration_mem {ι : Type} (T : Finset ι) (a : Fin T.card) : exists_weighted_enumeration T a ∈ T := (T.equivFin.symm a).2

theorem map_univ_enumeration {ι : Type} (T : Finset ι) : Finset.univ.map (exists_weighted_enumeration T) = T := by
  ext x
  refine ⟨fun hx => ?_, fun hx => Finset.mem_map.2 ⟨T.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact weighted_enumeration_mem T a
  · simp [exists_weighted_enumeration]

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.polynomial_specialization_property

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V MvPolynomial w_arith.V.EffectiveForm_1
open polynomial_specialization_property (iterated_valuation_index_bound iterate_double_add_two_pow)

theorem polynomial_specialization_11 : polynomial_specialization_property := by
  classical
  intro hC hS A m k ι Φ _ _ y ξ t J hA hk hξ hy blo_104
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ 2 ^ polynomial_specialization_property.iterated_valuation_index_bound A A := ⟨_, rfl⟩
  have c2 : 2 ≤ c := by
    rw [hc]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos
        (Nat.one_le_two_pow (n := polynomial_specialization_property.iterated_valuation_index_bound A A)))
  have hP1 : c ≤ polynomial_height_index A := by rw [hc]; exact polynomial_specialization_property.double_exp_le_height A
  have hP2 : (3 * c) ^ A ≤ polynomial_height_index A := by rw [hc]; exact polynomial_specialization_property.scaled_double_exp_pow_le_height A
  have extension_size_le : ∀ n ≤ polynomial_specialization_property.iterated_valuation_index_bound A A, 2 ^ 2 ^ n ≤ c := fun n hn => by
    rw [hc]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hn)
  clear hc
  generalize polynomial_height_index A = E at blo_104 hP1 hP2 ⊢
  have exists_residue_derivation_bounds : ∀ r j (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (X : ℕ), j + r = A → T.card ≤ r →
      (∀ a, t a ∈ T) → 2 ≤ X → (∀ i, IntegralPolynomialModel.projective_point_field_condition X (2 ^ 2 ^ polynomial_specialization_property.iterated_valuation_index_bound A j) (ρ i)) →
          polynomial_coordinate_family_condition T ρ y →
      (polynomial_specialization_property.iterate_double_add_two_pow m c r : ℝ) * Real.log X ≤ J → rational_tuple_condition m E J (y ∘ t) ∨
        ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧ LinearIndependent ℚ v ∧ rational_direction_bound ξ y v (2 * J) := by
    intro r
    induction r with
    | zero =>
      intro j T ρ X _ hT ht
      exact absurd (Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩) (by omega)
    | succ r ih =>
      intro j T ρ X h_loc_17545 hT ht hX hρ hE h_loc_3150
      have hs : 0 < T.card := Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩
      have L1 : polynomial_specialization_property.iterated_valuation_index_bound A (j + 1) ≤ polynomial_specialization_property.iterated_valuation_index_bound A A :=
          polynomial_specialization_property.iterated_bound_monotone A (by omega)
      have residue_subspace_relation := polynomial_specialization_property.le_iterated_polynomial_bound A j
      have binary_cubic_value_1 := polynomial_specialization_property.add_three_le_valuation_index_bound A (polynomial_specialization_property.iterated_valuation_index_bound A j)
      have hF : valuation_index_bound A (polynomial_specialization_property.iterated_valuation_index_bound A j) + 2 ≤ polynomial_specialization_property.iterated_valuation_index_bound A A := L1
      have q0 := polynomial_specialization_property.recursive_polynomial_step_bound m c (by omega) r
      have analytic_at_of_local_condition : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have exists_weighted_homogeneous_monic_relation : 2 ^ 2 ^ valuation_index_bound A (polynomial_specialization_property.iterated_valuation_index_bound A j) ≤ c := extension_size_le _ (by omega)
      have h_le_3676 : 2 ^ 2 ^ (valuation_index_bound A (polynomial_specialization_property.iterated_valuation_index_bound A j) + 2) ≤ c := extension_size_le _ hF
      have height_linear_forms_le : (2 * polynomial_specialization_property.iterate_double_add_two_pow m c r + 2) ^ 2 ^ 2 ^ valuation_index_bound A
          (polynomial_specialization_property.iterated_valuation_index_bound A j) ≤
          polynomial_specialization_property.iterate_double_add_two_pow m c (r + 1) :=
        Nat.pow_le_pow_right (by omega) exists_weighted_homogeneous_monic_relation
      have h4 : 4 * polynomial_specialization_property.iterate_double_add_two_pow m c r ≤ polynomial_specialization_property.iterate_double_add_two_pow m c (r + 1) :=
          polynomial_specialization_property.mul_four_le_mul_of_zero_or_le _ c c2
      have h_loc_2751 : ((4 * polynomial_specialization_property.iterate_double_add_two_pow m c r : ℕ) : ℝ) ≤ polynomial_specialization_property.iterate_double_add_two_pow m c
          (r + 1) := Nat.cast_le.2 h4
      push_cast at h_loc_2751
      have step := hS A (polynomial_specialization_property.iterated_valuation_index_bound A j) (2 * polynomial_specialization_property.iterate_double_add_two_pow m c r) X T.card
          ι Φ
          (polynomial_specialization_property.exists_weighted_enumeration T) ρ y ξ J hA residue_subspace_relation hs
        hX hρ (by rw [polynomial_specialization_property.map_univ_enumeration]; exact hE) hξ hy
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 height_linear_forms_le) analytic_at_of_local_condition) h_loc_3150)
      rcases step with ⟨v, wed_100, hfr⟩ | hrel
      · right
        refine ⟨T.card, v, ?_, wed_100, hfr⟩
        have h := Finset.card_le_card (s := Finset.univ.map t) (t := T) fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
          exact ht a
        simpa using h
      · obtain ⟨X', h_loc_12064, hX1, hX2⟩ := IntegralPolynomialModel.uniform_growth_estimate.algebraic_dependence_over_adjoin (J := J)
            (Q := polynomial_specialization_property.iterate_double_add_two_pow m c r)
          ((Nat.zero_le m).trans_lt q0) hX (le_trans (mul_le_mul_of_nonneg_right h_loc_2751 analytic_at_of_local_condition) h_loc_3150)
        have hX' : 2 ≤ X' := hX.trans h_loc_12064
        obtain ⟨H, H0, hH, lattice_hermite_polynomial⟩ := IntegralPolynomialModel.uniform_growth_estimate.tuple_height_implies_bounded_coordinates hs
            (by omega) hX' hX2 hrel
        have hinj := (polynomial_specialization_property.exists_weighted_enumeration T).injective
        have hb : T.card ≤ valuation_index_bound A (polynomial_specialization_property.iterated_valuation_index_bound A j) := by omega
        have hb2 := polynomial_specialization_property.double_exp_mul_add_sq_le hb
        have cut := hC X' (2 ^ 2 ^ valuation_index_bound A (polynomial_specialization_property.iterated_valuation_index_bound A j) * T.card + 1) k ι T ρ y t
            (rename (polynomial_specialization_property.exists_weighted_enumeration T) H)
          hX' hE (fun h => H0 (rename_injective _ hinj (h.trans (map_zero _).symm)))
          ((vars_rename _ H).trans fun x hx => by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
            exact polynomial_specialization_property.weighted_enumeration_mem T a)
          (polynomial_specialization_property.mul_108 hinj hH) (by rw [aeval_rename]; exact lattice_hermite_polynomial)
        rcases cut with exists_log_height_bound_of_monic | ⟨j', h_arg_4675, h_arg_7147, R, hR, hle_121⟩
        · left
          refine ⟨X', hX', le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q0.le)
            (Real.log_natCast_nonneg _)) hX1, polynomial_specialization_property.arithmetic_tuple_bound_mono (by omega) ?_ exists_log_height_bound_of_monic⟩
          exact ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)).trans
              (hb2.trans (h_le_3676.trans hP1))
        · refine ih (j + 1) (T.erase j') (Function.update ρ j' R) X' (by omega) ?_ ?_ hX' ?_ hle_121 hX1
          · rw [Finset.card_erase_of_mem h_arg_4675]
            omega
          · exact fun a => Finset.mem_erase.2 ⟨fun h => h_arg_7147 ⟨a, h⟩, ht a⟩
          · intro i
            rw [Function.update_apply]
            split_ifs with hi
            · exact polynomial_specialization_property.projective_point_field_condition_mono_1 hR (by omega) le_rfl hb2
            · exact polynomial_specialization_property.projective_point_field_condition_mono_1 (hρ i) (by omega) h_loc_12064
                (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
                  (polynomial_specialization_property.iterated_bound_monotone A (Nat.le_succ j))))
  have hQ : polynomial_specialization_property.iterate_double_add_two_pow m c A + 1 ≤ (m + 2) ^ E :=
    (polynomial_specialization_property.recursive_polynomial_bound_le_pow m c (by omega) A).trans
      (Nat.pow_le_pow_right (by omega) hP2)
  refine exists_residue_derivation_bounds A 0 Finset.univ (fun _ => 0) 2 (by omega) (by rw [Finset.card_univ]; omega)
    (fun a => Finset.mem_univ _) le_rfl (fun _ => ⟨by simp, by simp [IntegralPolynomialModel.coefficient_height]⟩)
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v wed_100 _ => funext fun l =>
        wed_100 l (Finset.mem_univ l)⟩ ?_
  have h2 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    rw [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc (polynomial_specialization_property.iterate_double_add_two_pow m c A : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤
      polynomial_specialization_property.iterate_double_add_two_pow m c A * 1 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ ((m + 2) ^ E : ℕ) := by rw [mul_one]; exact Nat.cast_le.2 (by omega)
    _ ≤ J := blo_104

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
