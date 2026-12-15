import P.InvariantPairApproximation_M68678

noncomputable section

namespace w_arith.BaseValGeom

open w_arith.PolyValuations
open Classical

namespace prime_valuation

open Polynomial IntermediateField Module

def lex_coordinate_hom : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun a := toLex ((ofLex a).1, 0)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((ofLex a).1 + (ofLex b).1, (0 : ℤ)) = toLex ((ofLex a).1, (0 : ℤ)) + toLex ((ofLex b).1, (0 : ℤ))
    rfl

def hom_100 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative lex_coordinate_hom)

theorem lex_value_decomposition (m : Multiplicative (ℝ ×ₗ ℤ)) :
    hom_100 (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem monotone_coarsening_1 : Monotone hom_100 := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      rw [lex_value_decomposition, lex_value_decomposition, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
        Prod.Lex.toLex_le_toLex]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, le_rfl⟩

theorem log_coarsening (γ : Γ) : eta_100 (hom_100 γ) = eta_100 γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp
  | coe m => simp [eta_100, lex_value_decomposition]

theorem order_coarsening (γ : Γ) : sum_109 (hom_100 γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [sum_109]
  | coe m => simp [sum_109, lex_value_decomposition]

theorem coarsening_eq_zero_iff (γ : Γ) : hom_100 γ = 0 ↔ γ = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp
  | coe m => simp [lex_value_decomposition]

theorem vanishing_bound_eq_of_equal_weight {γ γ' : Γ} (h0 : γ = 0 ↔ γ' = 0) (h : eta_100 γ = eta_100 γ') : hom_100 γ = hom_100 γ' := by
  induction γ using WithZero.recZeroCoe with
  | zero => rw [show γ' = 0 from h0.1 rfl]
  | coe m =>
    induction γ' using WithZero.recZeroCoe with
    | zero => exact absurd (h0.2 rfl) (by simp)
    | coe n =>
      simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
      rw [lex_value_decomposition, lex_value_decomposition, h]

def associated_valuation {F : Type} [Field F] (w : Valuation F Γ) : Valuation F Γ := w.map hom_100 monotone_coarsening_1

theorem associated_valuation_eq_bound {F : Type} [Field F] (w : Valuation F Γ) (g : F) : associated_valuation w g = hom_100 (w g) := rfl

theorem log_associated_valuation {F : Type} [Field F] (w : Valuation F Γ) (g : F) : eta_100 (associated_valuation w g) = eta_100 (w g) :=
  log_coarsening _

theorem order_associated_valuation {F : Type} [Field F] (w : Valuation F Γ) (g : F) : sum_109 (associated_valuation w g) = 0 :=
  order_coarsening _

theorem associated_eq_of_log_eq {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (h0 : a = 0 ↔ b = 0)
    (h : eta_100 (w a) = eta_100 (w b)) : associated_valuation w a = associated_valuation w b := by
  rw [associated_valuation_eq_bound, associated_valuation_eq_bound]
  exact vanishing_bound_eq_of_equal_weight (by simpa using h0) h

theorem associated_valuation_ext {F : Type} [Field F] (w w' : Valuation F Γ) (h : ∀ g, eta_100 (w g) = eta_100 (w' g)) :
    associated_valuation w = associated_valuation w' := by
  ext g
  rw [associated_valuation_eq_bound, associated_valuation_eq_bound]
  exact vanishing_bound_eq_of_equal_weight (by simp) (h g)

theorem associated_valuation_lt_one_of_negative_weight {F : Type} [Field F] (w : Valuation F Γ) {g : F} (h : eta_100 (w g) < 0) :
    associated_valuation w g < 1 := by
  rw [associated_valuation_eq_bound]
  have hg : w g ≠ 0 := by
    intro h0; rw [h0] at h; simp [eta_100] at h
  induction hγ : w g using WithZero.recZeroCoe with
  | zero => exact absurd hγ hg
  | coe m =>
    rw [hγ] at h
    simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
    rw [lex_value_decomposition, show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl h

theorem weighted_estimate_associated {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : WeightedFiberEstimate p w δ) : WeightedFiberEstimate p (associated_valuation w) δ := by
  have hm := monotone_coarsening_1
  refine ⟨fun g h' => ?_, fun g h' => ?_, ?_⟩
  · simp only [associated_valuation_eq_bound]
    rw [← hm.map_max, ← map_mul]
    exact hm (h.add g h')
  · simp only [associated_valuation_eq_bound]
    rw [← map_mul, ← map_mul]
    exact hm (h.mul g h')
  · simp only [associated_valuation_eq_bound]
    rw [← map_mul]
    exact hm h.prime

def padic_point_fiber {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Type :=
  {P : PadicAlgCl p × PadicAlgCl p // P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1}

theorem norm_sub_lt_one_trans {p : ℕ} [Fact p.Prime] {a b c : PadicAlgCl p} (h : ‖a - b‖ < 1)
    (h' : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact lt_of_le_of_lt this (max_lt h h')

def differential_family_estimate {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Setoid (padic_point_fiber α) where
  r P Q := ‖P.1.1 - Q.1.1‖ < 1 ∧ ‖P.1.2 - Q.1.2‖ < 1
  iseqv := ⟨fun P => by simp, fun h => ⟨by rw [norm_sub_rev]; exact h.1, by rw [norm_sub_rev]; exact h.2⟩,
    fun h h' => ⟨norm_sub_lt_one_trans h.1 h'.1, norm_sub_lt_one_trans h.2 h'.2⟩⟩

abbrev WittCoordinateLift {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Type := Option (Quotient (differential_family_estimate α))

def rep {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} (q : Quotient (differential_family_estimate α)) : PadicAlgCl p × PadicAlgCl p :=
  q.out.1

def local_parameter {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {α : PadicAlgCl p}
    (x y : F) : WittCoordinateLift α → F
  | none => x / y
  | some q => if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then x - algebraMap (PadicAlgCl p) F (rep q).1
      else y - algebraMap (PadicAlgCl p) F (rep q).2

def lift_coordinate_factor {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {α : PadicAlgCl p}
    (x y : F) : WittCoordinateLift α → F
  | none => y⁻¹
  | some q => if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then y - algebraMap (PadicAlgCl p) F (rep q).2
      else x - algebraMap (PadicAlgCl p) F (rep q).1

def witt_lift_equation {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} : WittCoordinateLift α → MvPolynomial (Fin 3) (PadicAlgCl p)
  | none => MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2
  | some q =>
    if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then
      MvPolynomial.C (-(2 * (rep q).2 + α * (rep q).1 + 1)⁻¹) *
        (MvPolynomial.C (α * (rep q).2 - 3 * (rep q).1 ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * (rep q).1) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)
    else
      MvPolynomial.C (-(α * (rep q).2 - 3 * (rep q).1 ^ 2)⁻¹) *
        (MvPolynomial.C (2 * (rep q).2 + α * (rep q).1 + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * (rep q).1) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)

theorem no_quadratic_tate_rational_root {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ 2 + (C α * X + 1) * P * Q = X ^ 3 * Q ^ 2) : False := by
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 2 * Q.natDegree + 3 := by
    rw [natDegree_X_pow_mul _ (pow_ne_zero _ hQ), natDegree_pow]
  have hL : (C α * X + 1 : K[X]).natDegree ≤ 1 := by compute_degree
  have hM : ((C α * X + 1) * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree :=
    natDegree_mul_le.trans (by
      have := natDegree_mul_le (p := C α * X + 1) (q := P)
      omega)
  by_cases hPQ : Q.natDegree + 2 ≤ P.natDegree
  · have hP2 : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow _ _
    have h1 := natDegree_add_eq_left_of_natDegree_lt (p := P ^ 2) (q := (C α * X + 1) * P * Q)
      (by omega)
    rw [h, hR, hP2] at h1
    omega
  · have h1 : (P ^ 2 + (C α * X + 1) * P * Q).natDegree ≤ 2 * Q.natDegree + 2 :=
      natDegree_add_le_of_degree_le (natDegree_pow_le.trans (by omega)) (hM.trans (by omega))
    rw [h, hR] at h1
    omega

theorem no_cubic_tate_rational_root {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ 3 - C α * X * P * Q ^ 2 = (X ^ 2 + X) * Q ^ 3) : False := by
  have h2 : (X ^ 2 + X : K[X]).natDegree = 2 := by compute_degree!
  have hR : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 3 * Q.natDegree + 2 := by
    rw [natDegree_mul (by intro h0; rw [h0] at h2; simp at h2) (pow_ne_zero _ hQ), h2,
      natDegree_pow]
    omega
  have hL : (C α * X : K[X]).natDegree ≤ 1 := by compute_degree
  have hM : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree :=
    natDegree_mul_le.trans (by
      have := natDegree_mul_le (p := C α * X) (q := P)
      have := natDegree_pow_le (p := Q) (n := 2)
      omega)
  by_cases hPQ : Q.natDegree + 1 ≤ P.natDegree
  · have h_loc_4302 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
    have h1 := natDegree_sub_eq_left_of_natDegree_lt (p := P ^ 3) (q := C α * X * P * Q ^ 2)
      (by omega)
    rw [h, hR, h_loc_4302] at h1
    omega
  · have h1 : (P ^ 3 - C α * X * P * Q ^ 2).natDegree ≤ 3 * Q.natDegree + 1 :=
      (natDegree_sub_le _ _).trans
        (max_le (natDegree_pow_le.trans (by omega)) (hM.trans (by omega)))
    rw [h, hR] at h1
    omega

theorem exists_polynomial_quotient_of_mem_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (u ρ : F)
    (hρ : ρ ∈ K⟮u⟯) : ∃ P Q : K[X], Q ≠ 0 ∧ aeval u Q ≠ 0 ∧ ρ = aeval u P / aeval u Q := by
  obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_simple_iff K ρ).1 hρ
  by_cases hQ : aeval u Q = 0
  · exact ⟨0, 1, one_ne_zero, by simp, by rw [h, hQ]; simp⟩
  · exact ⟨P, Q, by rintro rfl; simp at hQ, hQ, h⟩

theorem exists_constant_of_algebraic {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {y : F} (hy : IsAlgebraic K y) : ∃ c : K, algebraMap K F c = y :=
  minpoly.mem_range_of_degree_eq_one K y
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hy.isIntegral))

theorem finrank_adjoin_of_pair_generates {K F : Type} [Field K] [Field F] [Algebra K F] (u v : F)
    (h : K⟮u, v⟯ = ⊤) : finrank K⟮u⟯ F = finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) := by
  have h' : IntermediateField.adjoin K⟮u⟯ {v} = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, h]
  rw [h', IntermediateField.finrank_top']

theorem finrank_adjoin_tate_ordinate {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (u v : F)
    (hu : Transcendental K u) (he : v ^ 2 + algebraMap K F α * u * v + v = u ^ 3) :
    finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) = 2 := by
  have hgu : algebraMap K⟮u⟯ F (IntermediateField.AdjoinSimple.gen K u) = u :=
    IntermediateField.AdjoinSimple.algebraMap_gen K u
  have aev_102 : ∀ t : K, algebraMap K⟮u⟯ F (algebraMap K K⟮u⟯ t) = algebraMap K F t :=
    fun t => (IsScalarTower.algebraMap_apply K K⟮u⟯ F t).symm
  set g := IntermediateField.AdjoinSimple.gen K u with hg
  set q : K⟮u⟯[X] := X ^ 2 + C (algebraMap K K⟮u⟯ α * g + 1) * X - C (g ^ 3) with hq
  have scaled_root_bound : aeval v q = 0 := by
    simp only [hq, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_one, aev_102, hgu]
    linear_combination he
  have h_monic_17 : q.Monic := by rw [hq]; monicity!
  have exists_weighted_homogeneous_monic_relation : q.natDegree = 2 := by rw [hq]; compute_degree!
  have hnr : ∀ r : K⟮u⟯, ¬ q.IsRoot r := by
    intro r hr
    have h0 : q.eval r = 0 := hr
    have h1 := congrArg (algebraMap K⟮u⟯ F) h0
    simp only [hq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, map_sub,
      map_add, map_mul, map_pow, map_one, map_zero, aev_102, hgu] at h1
    obtain ⟨P, Q, hQ, h_loc_16678, hPQ⟩ := exists_polynomial_quotient_of_mem_adjoin (K := K) u (algebraMap K⟮u⟯ F r) r.2
    have e : aeval u (P ^ 2 + (C α * X + 1) * P * Q - X ^ 3 * Q ^ 2) = aeval u Q ^ 2 *
        ((algebraMap K⟮u⟯ F r) ^ 2 + (algebraMap K F α * u + 1) * algebraMap K⟮u⟯ F r - u ^ 3) := by
      rw [hPQ]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      field_simp
    have e0 : aeval u (P ^ 2 + (C α * X + 1) * P * Q - X ^ 3 * Q ^ 2) = 0 := by
      rw [e]
      have : (algebraMap K⟮u⟯ F r) ^ 2 + (algebraMap K F α * u + 1) * algebraMap K⟮u⟯ F r -
          u ^ 3 = 0 := by linear_combination h1
      rw [this, mul_zero]
    exact no_quadratic_tate_rational_root α P Q hQ (sub_eq_zero.1 ((transcendental_iff.1 hu) _ e0))
  have hint : IsIntegral K⟮u⟯ v := ⟨q, h_monic_17, by rw [← aeval_def]; exact scaled_root_bound⟩
  have hirr : Irreducible q :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [exists_weighted_homogeneous_monic_relation]; decide) hnr
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr scaled_root_bound h_monic_17,
    exists_weighted_homogeneous_monic_relation]

theorem finrank_adjoin_tate_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (u v : F)
    (hu : Transcendental K u) (he : u ^ 2 + algebraMap K F α * v * u + u = v ^ 3) :
    finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) = 3 := by
  have hgu : algebraMap K⟮u⟯ F (IntermediateField.AdjoinSimple.gen K u) = u :=
    IntermediateField.AdjoinSimple.algebraMap_gen K u
  have aev_102 : ∀ t : K, algebraMap K⟮u⟯ F (algebraMap K K⟮u⟯ t) = algebraMap K F t :=
    fun t => (IsScalarTower.algebraMap_apply K K⟮u⟯ F t).symm
  set g := IntermediateField.AdjoinSimple.gen K u with hg
  set q : K⟮u⟯[X] := X ^ 3 - C (algebraMap K K⟮u⟯ α * g) * X - C (g ^ 2 + g) with hq
  have scaled_root_bound : aeval v q = 0 := by
    simp only [hq, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_one, aev_102, hgu]
    linear_combination -he
  have h_monic_17 : q.Monic := by rw [hq]; monicity!
  have exists_weighted_homogeneous_monic_relation : q.natDegree = 3 := by rw [hq]; compute_degree!
  have hnr : ∀ r : K⟮u⟯, ¬ q.IsRoot r := by
    intro r hr
    have h0 : q.eval r = 0 := hr
    have h1 := congrArg (algebraMap K⟮u⟯ F) h0
    simp only [hq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, map_sub,
      map_add, map_mul, map_pow, map_one, map_zero, aev_102, hgu] at h1
    obtain ⟨P, Q, hQ, h_loc_16678, hPQ⟩ := exists_polynomial_quotient_of_mem_adjoin (K := K) u (algebraMap K⟮u⟯ F r) r.2
    have e : aeval u (P ^ 3 - C α * X * P * Q ^ 2 - (X ^ 2 + X) * Q ^ 3) = aeval u Q ^ 3 *
        ((algebraMap K⟮u⟯ F r) ^ 3 - algebraMap K F α * u * algebraMap K⟮u⟯ F r - (u ^ 2 + u)) := by
      rw [hPQ]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      field_simp
    have e0 : aeval u (P ^ 3 - C α * X * P * Q ^ 2 - (X ^ 2 + X) * Q ^ 3) = 0 := by
      rw [e]
      have : (algebraMap K⟮u⟯ F r) ^ 3 - algebraMap K F α * u * algebraMap K⟮u⟯ F r -
          (u ^ 2 + u) = 0 := by linear_combination h1
      rw [this, mul_zero]
    exact no_cubic_tate_rational_root α P Q hQ (sub_eq_zero.1 ((transcendental_iff.1 hu) _ e0))
  have hint : IsIntegral K⟮u⟯ v := ⟨q, h_monic_17, by rw [← aeval_def]; exact scaled_root_bound⟩
  have hirr : Irreducible q :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [exists_weighted_homogeneous_monic_relation]; decide) hnr
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr scaled_root_bound h_monic_17,
    exists_weighted_homogeneous_monic_relation]

theorem tate_coordinates_transcendental (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : TateNormalFormCoordinates D α x y) :
    y ≠ 0 ∧ Transcendental (PadicAlgCl p) y ∧ Transcendental (PadicAlgCl p) (x / y) ∧
      finrank (PadicAlgCl p)⟮x⟯ F = 2 ∧ finrank (PadicAlgCl p)⟮y⟯ F = 3 ∧
      finrank (PadicAlgCl p)⟮x / y⟯ F = 2 := by
  have he := hD.eq
  have hy0 : y ≠ 0 := by
    intro h0
    apply hD.free
    have hx : x ^ 3 = 0 := by rw [← he, h0]; ring
    rw [pow_eq_zero_iff (by norm_num)] at hx
    rw [hx]
    exact isAlgebraic_zero
  have hyT : Transcendental (PadicAlgCl p) y := by
    intro hy
    obtain ⟨c, hc⟩ := exists_constant_of_algebraic hy
    apply hD.free
    refine ⟨X ^ 3 - C (α * c) * X - C (c ^ 2 + c), ?_, ?_⟩
    · have hm : (X ^ 3 - C (α * c) * X - C (c ^ 2 + c) : (PadicAlgCl p)[X]).Monic := by
        monicity!
      exact hm.ne_zero
    · simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, hc]
      linear_combination -he
  have h_loc_16434 : Transcendental (PadicAlgCl p) (x / y) := by
    intro hz
    obtain ⟨c, hc⟩ := exists_constant_of_algebraic hz
    have hx : x = algebraMap (PadicAlgCl p) F c * y := by rw [hc]; field_simp
    apply hyT
    refine ⟨C (c ^ 3) * X ^ 2 - C (1 + α * c) * X - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun P => coeff P 0) h0
      simp at this
    · apply mul_left_cancel₀ hy0
      simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, map_one]
      rw [hx] at he
      linear_combination -he
  have hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2 := by
    rw [finrank_adjoin_of_pair_generates x y hD.gen]
    exact finrank_adjoin_tate_ordinate α x y hD.free he
  have h_loc_18248 : finrank (PadicAlgCl p)⟮y⟯ F = 3 := by
    rw [finrank_adjoin_of_pair_generates y x (by rw [Set.pair_comm]; exact hD.gen)]
    exact finrank_adjoin_tate_coordinate α y x hyT he
  have hd : finrank (PadicAlgCl p)⟮x / y⟯ F = 2 := by
    have h1 : x / y ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 : y⁻¹ ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hgen : (PadicAlgCl p)⟮x / y, y⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · have h3 := div_mem h1 h2
        have h4 : x / y / y⁻¹ = x := by field_simp
        rw [h4] at h3
        exact h3
      · have h3 := inv_mem h2
        rw [inv_inv] at h3
        exact h3
    rw [finrank_adjoin_of_pair_generates (x / y) y⁻¹ hgen]
    refine finrank_adjoin_tate_ordinate α (x / y) y⁻¹ h_loc_16434 ?_
    have h5 : y⁻¹ ^ 2 + algebraMap (PadicAlgCl p) F α * (x / y) * y⁻¹ + y⁻¹ - (x / y) ^ 3 =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / y ^ 3 := by
      field_simp
      ring
    rw [he, sub_self, zero_div, sub_eq_zero] at h5
    exact h5
  exact ⟨hy0, hyT, h_loc_16434, hx2, h_loc_18248, hd⟩

theorem norm_linear_combination_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K] {x y c d : K}
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖c * x + d * y‖ < 1 := by
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖c‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  · rw [norm_mul]
    calc ‖d‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem norm_padic_integer_le_one {p : ℕ} [Fact p.Prime] (c : Valued.integer (PadicAlgCl p)) :
    ‖(c : PadicAlgCl p)‖ ≤ 1 :=
  Valued.integer.mem_iff.1 c.2

theorem norm_lt_one_of_cube {K : Type*} [NormedField K] {x : K} (h : ‖x ^ 3‖ < 1) : ‖x‖ < 1 := by
  rw [norm_pow] at h
  by_contra hx
  push Not at hx
  exact absurd h (not_lt.2 (one_le_pow₀ hx))

theorem tate_partial_norm_eq_one (p : ℕ) [Fact p.Prime] (α a b : PadicAlgCl p) (h1 : ‖α‖ ≤ 1)
    (h2 : ‖α ^ 3 - 27‖ = 1) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖2 * b + α * a + 1‖ = 1 ∨ ‖α * b - 3 * a ^ 2‖ = 1 := by
  let A : Valued.integer (PadicAlgCl p) := ⟨α, Valued.integer.mem_iff.2 h1⟩
  let A' : Valued.integer (PadicAlgCl p) := ⟨a, Valued.integer.mem_iff.2 ha⟩
  let B : Valued.integer (PadicAlgCl p) := ⟨b, Valued.integer.mem_iff.2 hb⟩
  have hA : (A : PadicAlgCl p) = α := rfl
  have hA' : (A' : PadicAlgCl p) = a := rfl
  have hB : (B : PadicAlgCl p) = b := rfl
  have key : ∀ (c d : Valued.integer (PadicAlgCl p)) (x y : PadicAlgCl p), ‖x‖ < 1 → ‖y‖ < 1 →
      ‖(c : PadicAlgCl p) * x + (d : PadicAlgCl p) * y‖ < 1 := fun c d x y hx hy =>
    norm_linear_combination_lt_one (norm_padic_integer_le_one c) (norm_padic_integer_le_one d) hx hy
  by_contra hcon
  push Not at hcon
  obtain ⟨hu1, hv1⟩ := hcon
  have hu : ‖2 * b + α * a + 1‖ < 1 := by
    refine lt_of_le_of_ne ?_ hu1
    have := norm_padic_integer_le_one (((2 : ℕ) : Valued.integer (PadicAlgCl p)) * B + A * A' + 1)
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2 <;> push_cast <;> ring
  have wed_100 : ‖α * b - 3 * a ^ 2‖ < 1 := by
    refine lt_of_le_of_ne ?_ hv1
    have := norm_padic_integer_le_one (A * B + -(((3 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 2))
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2 <;> push_cast <;> ring
  have h0 : ‖b * (1 - b)‖ < 1 := by
    have := key (-A') (-(((2 : ℕ) : Valued.integer (PadicAlgCl p)) * B)) _ _ wed_100 hu
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2
    linear_combination 3 * he
  have h1b : ‖1 - b‖ ≤ 1 := by
    have := norm_padic_integer_le_one (1 + -B)
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    rwa [← sub_eq_add_neg] at this
  have hsplit : ‖b‖ < 1 ∨ ‖1 - b‖ < 1 := by
    by_contra hs
    push Not at hs
    rw [norm_mul] at h0
    exact absurd h0 (not_lt.2 (one_le_mul_of_one_le_of_one_le hs.1 hs.2))
  rcases hsplit with hb1 | he1
  · have analytic_germ_condition_holds : ‖a ^ 3‖ < 1 := by
      have := key (B + A * A' + 1) 0 _ _ hb1 hb1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      linear_combination (-1 : PadicAlgCl p) * he
    have harnack_imaginary_part := norm_lt_one_of_cube analytic_germ_condition_holds
    have hs : ‖2 * b + α * a + 1 - 2 * b‖ < 1 := by
      have := key 1 (-((2 : ℕ) : Valued.integer (PadicAlgCl p))) _ _ hu hb1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have bounded_field_representation_one : ‖(1 : PadicAlgCl p)‖ < 1 := by
      have := key 1 (-A) _ _ hs harnack_imaginary_part
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    rw [norm_one] at bounded_field_representation_one
    exact lt_irrefl _ bounded_field_representation_one
  · have s1 : ‖α * a + 3‖ < 1 := by
      have := key 1 ((2 : ℕ) : Valued.integer (PadicAlgCl p)) _ _ hu he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have s2 : ‖α - 3 * a ^ 2‖ < 1 := by
      have := key 1 A _ _ wed_100 he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have mul_vec_eq_zero_of_det_ne_zero : ‖a ^ 3 + 1‖ < 1 := by
      have := key 1 (1 + -B + -((3 : ℕ) : Valued.integer (PadicAlgCl p)) + -(A * A')) _ _ s1 he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      linear_combination (-1 : PadicAlgCl p) * he
    have determinant_product_equations_of_pos : ‖α ^ 3 - 27‖ < 1 := by
      have := key (A ^ 2 + ((3 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 2 * A +
          ((9 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 4)
        (((27 : ℕ) : Valued.integer (PadicAlgCl p)) * (A' ^ 3 + -1)) _ _ s2 mul_vec_eq_zero_of_det_ne_zero
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    rw [h2] at determinant_product_equations_of_pos
    exact lt_irrefl _ determinant_product_equations_of_pos

theorem norm_sub_le_one_1 {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

theorem tate_polynomial_monomial_expansion {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) :
    (witt_lift_equation (none : WittCoordinateLift α) : MvPolynomial (Fin 3) (PadicAlgCl p)) =
      MvPolynomial.monomial (Finsupp.single 0 3) 1 -
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) α -
        MvPolynomial.monomial (Finsupp.single 2 2) 1 := by
  show MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
    MvPolynomial.X 2 ^ 2 = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
    mul_one]

theorem cubic_monomial_coeff {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) (m : Fin 3 →₀ ℕ) :
    (witt_lift_equation (none : WittCoordinateLift α) : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m =
      (if Finsupp.single 0 3 = m then 1 else 0) -
        (if Finsupp.single 0 1 + Finsupp.single 2 1 = m then α else 0) -
        (if Finsupp.single 2 2 = m then 1 else 0) := by
  rw [tate_polynomial_monomial_expansion, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]

theorem tate_y_not_mem_adjoin_x {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : TateNormalFormCoordinates D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : y ∉ (PadicAlgCl p)⟮x⟯ := by
  intro hm
  have htop : (PadicAlgCl p)⟮x⟯ = ⊤ := by
    rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨IntermediateField.mem_adjoin_simple_self _ _, hm⟩
  rw [htop, IntermediateField.finrank_top] at hx2
  norm_num at hx2

theorem tate_coordinate_estimate {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : TateNormalFormCoordinates D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (a b c : PadicAlgCl p)
    (ha : a ≠ 0) (h : algebraMap (PadicAlgCl p) F a * y + algebraMap (PadicAlgCl p) F b * x +
      algebraMap (PadicAlgCl p) F c = 0) : False := by
  apply tate_y_not_mem_adjoin_x F D α x y hD hx2
  have hx : x ∈ (PadicAlgCl p)⟮x⟯ := IntermediateField.mem_adjoin_simple_self _ x
  have h1 : algebraMap (PadicAlgCl p) F a * y ∈ (PadicAlgCl p)⟮x⟯ := by
    rw [show algebraMap (PadicAlgCl p) F a * y =
      -(algebraMap (PadicAlgCl p) F b * x + algebraMap (PadicAlgCl p) F c) by
        linear_combination h]
    exact neg_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ b) hx)
      (IntermediateField.algebraMap_mem _ c))
  have h2 : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have h3 := mul_mem (inv_mem (IntermediateField.algebraMap_mem ((PadicAlgCl p)⟮x⟯) a)) h1
  rwa [inv_mul_cancel_left₀ h2] at h3

theorem tate_transcendental_parameter_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : TateNormalFormCoordinates D α x y)
    (h1 : ‖α‖ ≤ 1) (hy : y ≠ 0) (hz : Transcendental (PadicAlgCl p) (x / y))
    (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (hd : finrank (PadicAlgCl p)⟮x / y⟯ F = 2) :
    IsIntegralPlanePresentation (local_parameter x y (none : WittCoordinateLift α)) (0 : PadicAlgCl p) (lift_coordinate_factor x y (none : WittCoordinateLift α)) (witt_lift_equation (none : WittCoordinateLift α)) ∧
      D (local_parameter x y (none : WittCoordinateLift α)) ≠ 0 := by
  have hne_103 : D x ≠ 0 := by
    intro h0
    have hf := hD.field
    rw [h0] at hf
    apply tate_coordinate_estimate F D α x y hD hx2 2 α 1 two_ne_zero
    simp only [map_ofNat, map_one]
    linear_combination -hf
  have has_deriv_at_radial_eval := congrArg D hD.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at has_deriv_at_radial_eval
  have h_loc_16226 : D y * D x = (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y) * D x := by
    linear_combination has_deriv_at_radial_eval + D y * hD.field
  have hlo_117 : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := mul_right_cancel₀ hne_103 h_loc_16226
  refine ⟨?_, ?_⟩
  · show IsIntegralPlanePresentation (x / y) (0 : PadicAlgCl p) y⁻¹ (witt_lift_equation (none : WittCoordinateLift α))
    have hb : ∀ (b : Prop) [Decidable b] (t : PadicAlgCl p), ‖t‖ ≤ 1 →
        ‖(if b then t else 0)‖ ≤ 1 := by
      intro b _ t ht
      split_ifs <;> simp [ht]
    exact
      { thin := by simp
        free := hz
        gen := by
          rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff]
          have hz' : x / y ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          have he : y⁻¹ ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
          refine ⟨?_, ?_⟩
          · convert div_mem hz' he using 1
            field_simp
          · convert inv_mem he using 1
            exact (inv_inv y).symm
        int := by
          intro m
          rw [cubic_monomial_coeff]
          exact norm_sub_le_one_1 _ _
            (norm_sub_le_one_1 _ _ (hb _ _ (by simp)) (hb _ _ h1)) (hb _ _ (by simp))
        zero := by
          rw [cubic_monomial_coeff]
          simp
        one := by
          rw [cubic_monomial_coeff]
          simp [Finsupp.single_eq_single_iff]
        root := by
          show y⁻¹ = MvPolynomial.aeval ![x / y, algebraMap (PadicAlgCl p) F 0 / (x / y), y⁻¹]
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
              MvPolynomial.X 2 ^ 2)
          simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          field_simp
          linear_combination hD.eq
        least := by
          rw [hd]
          have e : (X - MvPolynomial.aeval ![C (x / y), C (algebraMap (PadicAlgCl p) F 0 / (x / y)),
              X] (witt_lift_equation (none : WittCoordinateLift α)) : F[X]) = C 1 * X ^ 2 +
                C (1 + algebraMap (PadicAlgCl p) F α * (x / y)) * X + C (-(x / y) ^ 3) := by
            show X - MvPolynomial.aeval _ (MvPolynomial.X 0 ^ 3 -
              MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2) = _
            simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
              Polynomial.algebraMap_apply]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, map_add, map_mul, map_neg, map_one, map_pow]
            ring
          rw [e, natDegree_quadratic one_ne_zero] }
  · show D (x / y) ≠ 0
    intro h0
    have e : x = x / y * y := by field_simp
    have h3 : D x = x / y * D y := by
      conv_lhs => rw [e]
      rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
    have h4 : y * D x = x * D y := by
      rw [h3]
      field_simp
    have h5 : y * (y + algebraMap (PadicAlgCl p) F α * x + 2) = 0 := by
      linear_combination -h4 + y * hD.field - x * hlo_117 + 3 * hD.eq
    rcases mul_eq_zero.1 h5 with abv_100 | abv_100
    · exact hy abv_100
    · apply tate_coordinate_estimate F D α x y hD hx2 1 α 2 one_ne_zero
      simp only [map_ofNat, map_one, one_mul]
      exact abv_100

theorem transcendental_sub_constant {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    (hx : Transcendental K x) (a : K) : Transcendental K (x - algebraMap K F a) := by
  intro h
  apply hx
  simpa using h.add (isAlgebraic_algebraMap (R := K) (A := F) a)

theorem adjoin_sub_constant {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) (a : K) :
    K⟮x - algebraMap K F a⟯ = K⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self K x)
      (IntermediateField.algebraMap_mem _ a)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := add_mem (IntermediateField.mem_adjoin_simple_self K (x - algebraMap K F a))
      (IntermediateField.algebraMap_mem K⟮x - algebraMap K F a⟯ a)
    simpa using this

theorem mem_of_sub_scalar_mem {K F : Type} [Field K] [Field F] [Algebra K F]
    {E : IntermediateField K F} {u : F} (a : K) (h : u - algebraMap K F a ∈ E) : u ∈ E := by
  simpa using add_mem h (E.algebraMap_mem a)

theorem eq_top_of_contains_generating_pair {K F : Type} [Field K] [Field F] [Algebra K F] {x y : F}
    (h : K⟮x, y⟯ = ⊤) {E : IntermediateField K F} (hx : x ∈ E) (hy : y ∈ E) : E = ⊤ := by
  rw [eq_top_iff, ← h, IntermediateField.adjoin_le_iff]
  exact Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩

theorem tate_ordinate_not_mem (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : TateNormalFormCoordinates D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) :
    y ∉ (PadicAlgCl p)⟮x⟯ := by
  intro hy
  have h := eq_top_of_contains_generating_pair hD.gen (IntermediateField.mem_adjoin_simple_self _ x) hy
  have h1 := IntermediateField.finrank_eq_one_iff_eq_top.2 h
  omega

theorem nat_cast_ne_zero_1 (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  have : algebraMap (PadicAlgCl p) F n ≠ 0 :=
    (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)
  simpa using this

theorem tate_derivation_ne_zero (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : TateNormalFormCoordinates D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : D x ≠ 0 := by
  intro h0
  apply tate_ordinate_not_mem p hD hx2
  have h2 : ((2 : ℕ) : F) ≠ 0 := nat_cast_ne_zero_1 p 2 (by norm_num)
  have hy : y = algebraMap (PadicAlgCl p) F (-(2 : PadicAlgCl p)⁻¹) *
      (algebraMap (PadicAlgCl p) F α * x + 1) := by
    have := hD.field
    rw [h0] at this
    simp only [map_neg, map_inv₀, map_ofNat]
    push_cast at h2
    field_simp
    linear_combination -this
  rw [hy]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (add_mem (mul_mem
    (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ x))
    (one_mem _))

theorem tate_derivation_y_ne_zero (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : TateNormalFormCoordinates D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : D y ≠ 0 := by
  have hx := tate_derivation_ne_zero p hD hx2
  have hd : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
    have h := congrArg D hD.eq
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, D.map_algebraMap,
      smul_eq_mul] at h
    rw [hD.field] at h hx
    apply mul_left_cancel₀ hx
    simp only [nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  intro h0
  rw [h0] at hd
  apply tate_ordinate_not_mem p hD hx2
  have h3 : ((3 : ℕ) : F) ≠ 0 := nat_cast_ne_zero_1 p 3 (by norm_num)
  push_cast at h3
  by_cases hα : α = 0
  · exfalso
    apply hD.free
    have : x = 0 := by
      rw [hα, map_zero, zero_mul, sub_zero] at hd
      have : x ^ 2 = 0 := by
        rcases mul_eq_zero.1 hd.symm with h | h
        · exact absurd h h3
        · exact h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [this]
    exact isAlgebraic_zero
  · have hα' : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).2 hα
    have hy : y = algebraMap (PadicAlgCl p) F (3 * α⁻¹) * (x * x) := by
      simp only [map_mul, map_inv₀, map_ofNat]
      field_simp
      linear_combination hd
    rw [hy]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.mem_adjoin_simple_self _ x)
        (IntermediateField.mem_adjoin_simple_self _ x))

theorem norm_coeff_add_le_one {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 := by
  intro m
  have e : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP m) (hQ m))

theorem coeff_norm_neg_le_one {p : ℕ} [Fact p.Prime] {P : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) : ∀ m, ‖(-P).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_neg, norm_neg]
  exact hP m

theorem sub_coeff_norm_le_one {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact norm_coeff_add_le_one hP (coeff_norm_neg_le_one hQ)

theorem norm_coeff_mul_le_one {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (hP _) (hQ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem constant_coeff_norm_le_one {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : ‖c‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C c : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · simp

theorem norm_coeff_X_le_one {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs
  · simp
  · simp

theorem norm_coeff_X_pow_le_one {p : ℕ} [Fact p.Prime] (i : Fin 3) (n : ℕ) :
    ∀ m, ‖(MvPolynomial.X i ^ n : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_X_pow]
  split_ifs
  · simp
  · simp

theorem padic_nat_cast_norm_le_one {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem padic_unit_ball_mul {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (wed_100 : ‖v‖ ≤ 1) : ‖u * v‖ ≤ 1 := by
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul hu wed_100 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem unit_ball_closed_under_addition {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (wed_100 : ‖v‖ ≤ 1) : ‖u + v‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu wed_100)

theorem norm_sub_le_one {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (wed_100 : ‖v‖ ≤ 1) : ‖u - v‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact unit_ball_closed_under_addition hu (by rwa [norm_neg])

theorem vec_three_zero {R : Type} (a b c : R) : (![a, b, c] : Fin 3 → R) 0 = a := rfl

theorem vec_three_two {R : Type} (a b c : R) : (![a, b, c] : Fin 3 → R) 2 = c := rfl

theorem tate_coordinate_estimate_1 (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2)
    (a b : PadicAlgCl p) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hf : ‖2 * b + α * a + 1‖ = 1) :
    IsIntegralPlanePresentation (x - algebraMap (PadicAlgCl p) F a) (0 : PadicAlgCl p)
      (y - algebraMap (PadicAlgCl p) F b)
      (MvPolynomial.C (-(2 * b + α * a + 1)⁻¹) *
        (MvPolynomial.C (α * b - 3 * a ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)) ∧
      D (x - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
  have eq_zero_of_rat_mul_integral : 2 * b + α * a + 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  have hι : algebraMap (PadicAlgCl p) F (2 * b + α * a + 1) ≠ 0 := (_root_.map_ne_zero _).2 eq_zero_of_rat_mul_integral
  have lie_bracket_eq_zero_of_ne := congrArg (algebraMap (PadicAlgCl p) F) he
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at lie_bracket_eq_zero_of_ne hι
  have hk : ‖-(2 * b + α * a + 1)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, hf, inv_one]
  have h3 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast padic_nat_cast_norm_le_one (p := p) 3
  have polynomial_differentiation : ‖a ^ 2‖ ≤ 1 := by rw [pow_two]; exact padic_unit_ball_mul ha ha
  have hfx : ‖α * b - 3 * a ^ 2‖ ≤ 1 :=
    norm_sub_le_one (padic_unit_ball_mul h1 hb) (padic_unit_ball_mul h3 polynomial_differentiation)
  have h3a : ‖3 * a‖ ≤ 1 := padic_unit_ball_mul h3 ha
  refine ⟨⟨by simp, transcendental_sub_constant hD.free a, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply eq_top_of_contains_generating_pair hD.gen
    · exact mem_of_sub_scalar_mem a (IntermediateField.mem_adjoin_pair_left _ _ _)
    · exact mem_of_sub_scalar_mem b (IntermediateField.mem_adjoin_pair_right _ _ _)
  · exact norm_coeff_mul_le_one (constant_coeff_norm_le_one hk) (sub_coeff_norm_le_one (sub_coeff_norm_le_one
      (norm_coeff_add_le_one (norm_coeff_add_le_one (norm_coeff_mul_le_one (constant_coeff_norm_le_one hfx)
      (norm_coeff_X_le_one 0)) (norm_coeff_X_pow_le_one 2 2)) (norm_coeff_mul_le_one
      (norm_coeff_mul_le_one (constant_coeff_norm_le_one h1) (norm_coeff_X_le_one 0)) (norm_coeff_X_le_one 2)))
      (norm_coeff_mul_le_one (constant_coeff_norm_le_one h3a) (norm_coeff_X_pow_le_one 0 2)))
      (norm_coeff_X_pow_le_one 0 3))
  · rw [← MvPolynomial.constantCoeff_eq]
    simp
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff, mul_assoc]
  · have key : (2 * algebraMap (PadicAlgCl p) F b + algebraMap (PadicAlgCl p) F α *
        algebraMap (PadicAlgCl p) F a + 1) * (y - algebraMap (PadicAlgCl p) F b) +
        ((algebraMap (PadicAlgCl p) F α * algebraMap (PadicAlgCl p) F b -
          3 * algebraMap (PadicAlgCl p) F a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) +
        (y - algebraMap (PadicAlgCl p) F b) ^ 2 + algebraMap (PadicAlgCl p) F α *
          (x - algebraMap (PadicAlgCl p) F a) * (y - algebraMap (PadicAlgCl p) F b) -
        3 * algebraMap (PadicAlgCl p) F a * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
        (x - algebraMap (PadicAlgCl p) F a) ^ 3) = 0 := by
      linear_combination hD.eq - lie_bracket_eq_zero_of_ne
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_inv₀, map_ofNat, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, vec_three_zero, vec_three_two]
    rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hι]
    linear_combination key
  · rw [adjoin_sub_constant, hx2]
    have hq : (Polynomial.X - MvPolynomial.aeval ![Polynomial.C (x - algebraMap (PadicAlgCl p) F a),
        Polynomial.C (algebraMap (PadicAlgCl p) F 0 / (x - algebraMap (PadicAlgCl p) F a)),
        Polynomial.X]
        (MvPolynomial.C (-(2 * b + α * a + 1)⁻¹) *
        (MvPolynomial.C (α * b - 3 * a ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)) : F[X]) =
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹)) * Polynomial.X ^ 2 +
        Polynomial.C (1 - algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹) *
          algebraMap (PadicAlgCl p) F α * (x - algebraMap (PadicAlgCl p) F a)) * Polynomial.X +
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹) *
          (algebraMap (PadicAlgCl p) F (α * b - 3 * a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) -
          algebraMap (PadicAlgCl p) F (3 * a) * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
          (x - algebraMap (PadicAlgCl p) F a) ^ 3)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Polynomial.C_1,
        vec_three_zero, vec_three_two]
      ring
    rw [hq]
    refine Polynomial.natDegree_quadratic ?_
    rw [neg_ne_zero, map_neg, neg_ne_zero]
    exact (_root_.map_ne_zero _).2 (inv_ne_zero eq_zero_of_rat_mul_integral)
  · rw [map_sub, D.map_algebraMap, sub_zero]
    exact tate_derivation_ne_zero p hD hx2

theorem tate_transcendental_y_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (hy : Transcendental (PadicAlgCl p) y)
    (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (h_loc_18248 : finrank (PadicAlgCl p)⟮y⟯ F = 3)
    (a b : PadicAlgCl p) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hf : ‖α * b - 3 * a ^ 2‖ = 1) :
    IsIntegralPlanePresentation (y - algebraMap (PadicAlgCl p) F b) (0 : PadicAlgCl p)
      (x - algebraMap (PadicAlgCl p) F a)
      (MvPolynomial.C (-(α * b - 3 * a ^ 2)⁻¹) *
        (MvPolynomial.C (2 * b + α * a + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)) ∧
      D (y - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
  have eq_zero_of_rat_mul_integral : α * b - 3 * a ^ 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  have hι : algebraMap (PadicAlgCl p) F (α * b - 3 * a ^ 2) ≠ 0 :=
    (_root_.map_ne_zero _).2 eq_zero_of_rat_mul_integral
  have lie_bracket_eq_zero_of_ne := congrArg (algebraMap (PadicAlgCl p) F) he
  simp only [map_add, map_mul, map_pow] at lie_bracket_eq_zero_of_ne
  simp only [map_sub, map_mul, map_pow, map_ofNat] at hι
  have hk : ‖-(α * b - 3 * a ^ 2)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, hf, inv_one]
  have h2 : ‖(2 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast padic_nat_cast_norm_le_one (p := p) 2
  have h3 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast padic_nat_cast_norm_le_one (p := p) 3
  have hfy : ‖2 * b + α * a + 1‖ ≤ 1 := unit_ball_closed_under_addition (unit_ball_closed_under_addition
    (padic_unit_ball_mul h2 hb) (padic_unit_ball_mul h1 ha)) norm_one.le
  have h3a : ‖3 * a‖ ≤ 1 := padic_unit_ball_mul h3 ha
  refine ⟨⟨by simp, transcendental_sub_constant hy b, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply eq_top_of_contains_generating_pair hD.gen
    · exact mem_of_sub_scalar_mem a (IntermediateField.mem_adjoin_pair_right _ _ _)
    · exact mem_of_sub_scalar_mem b (IntermediateField.mem_adjoin_pair_left _ _ _)
  · exact norm_coeff_mul_le_one (constant_coeff_norm_le_one hk) (sub_coeff_norm_le_one (sub_coeff_norm_le_one
      (norm_coeff_add_le_one (norm_coeff_add_le_one (norm_coeff_mul_le_one (constant_coeff_norm_le_one hfy)
      (norm_coeff_X_le_one 0)) (norm_coeff_X_pow_le_one 0 2)) (norm_coeff_mul_le_one
      (norm_coeff_mul_le_one (constant_coeff_norm_le_one h1) (norm_coeff_X_le_one 0)) (norm_coeff_X_le_one 2)))
      (norm_coeff_mul_le_one (constant_coeff_norm_le_one h3a) (norm_coeff_X_pow_le_one 2 2)))
      (norm_coeff_X_pow_le_one 2 3))
  · rw [← MvPolynomial.constantCoeff_eq]
    simp
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff, mul_assoc]
  · have key : (algebraMap (PadicAlgCl p) F α * algebraMap (PadicAlgCl p) F b -
        3 * algebraMap (PadicAlgCl p) F a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) +
        ((2 * algebraMap (PadicAlgCl p) F b + algebraMap (PadicAlgCl p) F α *
          algebraMap (PadicAlgCl p) F a + 1) * (y - algebraMap (PadicAlgCl p) F b) +
        (y - algebraMap (PadicAlgCl p) F b) ^ 2 + algebraMap (PadicAlgCl p) F α *
          (y - algebraMap (PadicAlgCl p) F b) * (x - algebraMap (PadicAlgCl p) F a) -
        3 * algebraMap (PadicAlgCl p) F a * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
        (x - algebraMap (PadicAlgCl p) F a) ^ 3) = 0 := by
      linear_combination hD.eq - lie_bracket_eq_zero_of_ne
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_inv₀, map_ofNat, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, vec_three_zero, vec_three_two]
    rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hι]
    linear_combination key
  · rw [adjoin_sub_constant, h_loc_18248]
    have hq : (Polynomial.X - MvPolynomial.aeval ![Polynomial.C (y - algebraMap (PadicAlgCl p) F b),
        Polynomial.C (algebraMap (PadicAlgCl p) F 0 / (y - algebraMap (PadicAlgCl p) F b)),
        Polynomial.X]
        (MvPolynomial.C (-(α * b - 3 * a ^ 2)⁻¹) *
        (MvPolynomial.C (2 * b + α * a + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)) : F[X]) =
        Polynomial.C (algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹)) * Polynomial.X ^ 3 +
        Polynomial.C (algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          algebraMap (PadicAlgCl p) F (3 * a)) * Polynomial.X ^ 2 +
        Polynomial.C (1 - algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          algebraMap (PadicAlgCl p) F α * (y - algebraMap (PadicAlgCl p) F b)) * Polynomial.X +
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          (algebraMap (PadicAlgCl p) F (2 * b + α * a + 1) *
            (y - algebraMap (PadicAlgCl p) F b) + (y - algebraMap (PadicAlgCl p) F b) ^ 2)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Polynomial.C_1,
        vec_three_zero, vec_three_two]
      ring
    rw [hq]
    refine Polynomial.natDegree_cubic ?_
    rw [map_neg, neg_ne_zero]
    exact (_root_.map_ne_zero _).2 (inv_ne_zero eq_zero_of_rat_mul_integral)
  · rw [map_sub, D.map_algebraMap, sub_zero]
    exact tate_derivation_y_ne_zero p hD hx2

theorem tate_good_reduction_quotient (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : TateNormalFormCoordinates D α x y)
    (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (q : Quotient (differential_family_estimate α))
    (hy : Transcendental (PadicAlgCl p) y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2)
    (h_loc_18248 : finrank (PadicAlgCl p)⟮y⟯ F = 3)
    (hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 ∨ ‖α * (rep q).2 - 3 * (rep q).1 ^ 2‖ = 1) :
    IsIntegralPlanePresentation (local_parameter x y (some q : WittCoordinateLift α)) (0 : PadicAlgCl p) (lift_coordinate_factor x y (some q : WittCoordinateLift α)) (witt_lift_equation (some q : WittCoordinateLift α)) ∧
      D (local_parameter x y (some q : WittCoordinateLift α)) ≠ 0 := by
  have hq : (rep q).2 ^ 2 + α * (rep q).1 * (rep q).2 + (rep q).2 = (rep q).1 ^ 3 ∧
      ‖(rep q).1‖ ≤ 1 ∧ ‖(rep q).2‖ ≤ 1 := q.out.2
  simp only [local_parameter, lift_coordinate_factor, witt_lift_equation]
  split_ifs with hf
  · exact tate_coordinate_estimate_1 p F D α x y hD h1 hx2 _ _ hq.1 hq.2.1 hq.2.2 hf
  · exact tate_transcendental_y_bound p F D α x y hD h1 hy hx2 h_loc_18248 _ _ hq.1 hq.2.1 hq.2.2
      (hs.resolve_left hf)

theorem first_coordinate_mono {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') : eta_100 γ ≤ eta_100 γ' := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    induction γ' using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := h
      simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem le_one_of_log_nonpos_1 {γ : Γ} (ho : sum_109 γ = 0) (hl : eta_100 γ ≤ 0) : γ ≤ 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at ho hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    show Multiplicative.toAdd m ≤ toLex ((0 : ℝ), (0 : ℤ))
    rw [Prod.Lex.le_iff]
    rcases hl.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, ho.le⟩

theorem eq_one_of_order_log_zero {γ : Γ} (h0 : γ ≠ 0) (ho : sum_109 γ = 0) (hl : eta_100 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at ho hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_inj]
    exact (Prod.ext hl ho : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)))

theorem lt_one_of_log_neg_2 {γ : Γ} (hl : eta_100 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    show Multiplicative.toAdd m < toLex ((0 : ℝ), (0 : ℤ))
    rw [Prod.Lex.lt_iff]
    exact Or.inl hl

theorem exists_radius_with_log_near_zero (p : ℕ) [Fact p.Prime] (r ε : ℝ) (hr : r < 1) (hε : 0 < ε) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ ∧ -ε < Real.log ‖ρ‖ := by
  have tangent_size_one_of_height_axioms : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have tan_101 : 0 < ‖(p : PadicAlgCl p)‖ := by
    rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_lt_325 : Real.log ‖(p : PadicAlgCl p)‖ < 0 := Real.log_neg tan_101 tangent_size_one_of_height_axioms
  have h_ne_zero_529 : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h_lt_51 : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  have hm0 : max (-ε) (Real.log (max r (1 / 2))) < 0 :=
    max_lt (by linarith) (Real.log_neg h_ne_zero_529 h_lt_51)
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (Real.log ‖(p : PadicAlgCl p)‖ / max (-ε) (Real.log (max r (1 / 2))))
  have hnpos : (0 : ℝ) < n := lt_trans (div_pos_of_neg_of_neg h_lt_325 hm0) hn
  have form_nonneg_of_mem : 0 < n := by exact_mod_cast hnpos
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) form_nonneg_of_mem
  have h_lt_505 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow form_nonneg_of_mem.ne'] at hρ
    rw [← hρ, norm_zero] at tan_101
    exact lt_irrefl _ tan_101
  have h_lt_112 : 0 < ‖ρ‖ := norm_pos_iff.2 h_lt_505
  have exh_100 : Real.log ‖ρ‖ = Real.log ‖(p : PadicAlgCl p)‖ / n := by
    rw [← hρ, norm_pow, Real.log_pow]
    field_simp
  have hlt : max (-ε) (Real.log (max r (1 / 2))) < Real.log ‖ρ‖ := by
    rw [exh_100, lt_div_iff₀ hnpos]
    have := (div_lt_iff_of_neg hm0).1 hn
    linarith [mul_comm (n : ℝ) (max (-ε) (Real.log (max r (1 / 2))))]
  refine ⟨ρ, h_lt_505, ?_, ?_, ?_⟩
  · exact (Real.log_neg_iff h_lt_112).1 (by rw [exh_100]; exact div_neg_of_neg_of_pos h_lt_325 hnpos)
  · have h1 : Real.log (max r (1 / 2)) < Real.log ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) hlt
    have h2 : max r (1 / 2) < ‖ρ‖ := (Real.log_lt_log_iff h_ne_zero_529 h_lt_112).1 h1
    exact lt_of_le_of_lt (le_max_left _ _) h2
  · exact lt_of_le_of_lt (le_max_left _ _) hlt

theorem mul_le_of_neg_small (c s ε : ℝ) (hs : s < 0) (hε : -s < ε / (|c| + 1)) : c * s ≤ ε := by
  have h1 : c * s ≤ |c| * -s := by
    have := le_abs_self (c * s)
    rw [abs_mul, abs_of_neg hs] at this
    exact this
  have h2 : 0 < |c| + 1 := by positivity
  have h3 : (|c| + 1) * -s < ε := by rwa [lt_div_iff₀ h2, mul_comm] at hε
  nlinarith [abs_nonneg c]

theorem small_range_zero_center {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    SmallRangeSequence (0 : PadicAlgCl p) 0 ρ :=
  ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.2 h0⟩

theorem local_section_germ_estimate_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AnalyticLocalSection l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) :
    ∃ r : ℝ, r < 1 ∧ ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → r < ‖ρ‖ →
      eta_100 (H.v 0 ρ g) = eta_100 (w g) + sum_109 (w g) * Real.log ‖ρ‖ := by
  obtain ⟨r, hr, h⟩ := hw.2 g hg
  refine ⟨r, hr, fun ρ h0 h1 h2 => ?_⟩
  simpa using h ρ (small_range_zero_center h0 h1) (by simpa using h2)

theorem local_section_germ_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AnalyticLocalSection l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) (M : ℝ) (h : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → eta_100 (H.v 0 ρ g) ≤ M) :
    eta_100 (w g) ≤ M := by
  obtain ⟨r, hr, hg'⟩ := local_section_germ_estimate_2 hw hg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ, h0, h1, h2, h3⟩ :=
    exists_radius_with_log_near_zero p r (ε / (|((sum_109 (w g) : ℤ) : ℝ)| + 1)) hr (by positivity)
  have e := hg' ρ h0 h1 h2
  have hle := h ρ h0 h1
  have hs : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
  have := mul_le_of_neg_small (-((sum_109 (w g) : ℤ) : ℝ)) (Real.log ‖ρ‖) ε hs
    (by rw [abs_neg]; linarith)
  linarith

theorem zero_section_germ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AnalyticLocalSection l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) (M N : ℝ)
    (h : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → M + N * Real.log ‖ρ‖ ≤ eta_100 (H.v 0 ρ g)) :
    M ≤ eta_100 (w g) := by
  obtain ⟨r, hr, hg'⟩ := local_section_germ_estimate_2 hw hg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ, h0, h1, h2, h3⟩ :=
    exists_radius_with_log_near_zero p r (ε / (|((sum_109 (w g) : ℤ) : ℝ) - N| + 1)) hr (by positivity)
  have e := hg' ρ h0 h1 h2
  have hle := h ρ h0 h1
  have hs : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
  have := mul_le_of_neg_small (((sum_109 (w g) : ℤ) : ℝ) - N) (Real.log ‖ρ‖) ε hs (by linarith)
  linarith

theorem analytic_germ_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AnalyticLocalSection l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (t : PadicAlgCl p) :
    eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      sum_109 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  by_cases ht : t = 0
  · subst ht; simp [eta_100, sum_109]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (_root_.map_ne_zero _).2 ht
  have wed_100 : ∀ ρ, eta_100 (H.v 0 ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun ρ => H.norm 0 ρ t
  have hL : eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    le_antisymm (local_section_germ_comparison hw hg _ fun ρ _ _ => (wed_100 ρ).le)
      (zero_section_germ hw hg _ 0 fun ρ _ _ => by rw [wed_100]; simp)
  refine ⟨hL, ?_⟩
  obtain ⟨r, hr, h⟩ := local_section_germ_estimate_2 hw hg
  obtain ⟨ρ, h0, h1, h2, -⟩ := exists_radius_with_log_near_zero p r 1 hr one_pos
  have e := h ρ h0 h1 h2
  rw [wed_100, hL] at e
  have hs : Real.log ‖ρ‖ ≠ 0 := (Real.log_neg (norm_pos_iff.2 h0) h1).ne
  have h' : ((sum_109 (w (algebraMap (PadicAlgCl p) F t)) : ℤ) : ℝ) * Real.log ‖ρ‖ = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h').resolve_right hs

theorem zero_section_radius {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : AnalyticLocalSection l D z (0 : PadicAlgCl p)) {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) =
      P.support.sup fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have hg := H.pow_dvd_of_mem_sup_span 0 ρ (small_range_zero_center h0 h1) (P.comp (C ρ * X))
  have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X) = z := by
    have : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 h0
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  rw [aeval_comp, hz] at hg
  rw [hg]
  have hs : (P.comp (C ρ * X)).support = P.support := by
    ext n
    simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, h0]
  rw [hs]
  simp only [comp_C_mul_X_coeff]

theorem log_norm_mul_pow {p : ℕ} [Fact p.Prime] {t ρ : PadicAlgCl p} (ht : t ≠ 0) (h0 : ρ ≠ 0)
    (n : ℕ) : Real.log ‖t * ρ ^ n‖ = Real.log ‖t‖ + n * Real.log ‖ρ‖ := by
  rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 ht)
    (pow_ne_zero _ (norm_ne_zero_iff.2 h0)), Real.log_pow]

theorem germ_valuation_bound_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AnalyticLocalSection l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (P : (PadicAlgCl p)[X]) (hg : aeval z P ≠ 0) (k : ℕ) (hk : k ∈ P.support)
    (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff k‖) :
    eta_100 (w (aeval z P)) = Real.log ‖P.coeff k‖ := by
  have hP : P ≠ 0 := by rintro rfl; exact hg (by simp)
  have eva_108 := Polynomial.support_nonempty.2 hP
  have h_loc_24255 : P.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  apply le_antisymm
  · apply local_section_germ_comparison hw hg
    intro ρ h0 h1
    obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup P.support eva_108
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)))
    have commute_adjoin_of_commute_pow : P.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
    rw [zero_section_radius H h0 h1, e, H.norm, log_norm_mul_pow commute_adjoin_of_commute_pow h0]
    have h2 : Real.log ‖P.coeff m‖ ≤ Real.log ‖P.coeff k‖ :=
      Real.log_le_log (norm_pos_iff.2 commute_adjoin_of_commute_pow) (hmax m hm)
    have h3 : (m : ℝ) * Real.log ‖ρ‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (norm_nonneg _) h1.le)
    linarith
  · apply zero_section_germ hw hg _ (P.natDegree : ℝ)
    intro ρ h0 h1
    have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≤ H.v 0 ρ (aeval z P) := by
      rw [zero_section_radius H h0 h1]
      exact Finset.le_sup
        (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n))) hk
    have h_ne_zero_207 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero h_loc_24255 (pow_ne_zero _ h0)
    have h2 := first_coordinate_mono h_ne_zero_207 hle
    rw [H.norm, log_norm_mul_pow h_loc_24255 h0] at h2
    have h3 : (P.natDegree : ℝ) * Real.log ‖ρ‖ ≤ (k : ℝ) * Real.log ‖ρ‖ :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast le_natDegree_of_mem_supp k hk)
        (Real.log_nonpos (norm_nonneg _) h1.le)
    linarith

theorem germ_valuation_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p}
    {z : F} {H : AnalyticLocalSection l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    associated_valuation w (aeval z P) = P.support.sup fun n => associated_valuation w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
  by_cases hP : P = 0
  · subst hP
    simp [associated_valuation_eq_bound, (coarsening_eq_zero_iff 0).2 rfl]
  have eva_108 := Polynomial.support_nonempty.2 hP
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖) eva_108
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup P.support eva_108
    (fun n => associated_valuation w (algebraMap (PadicAlgCl p) F (P.coeff n)))
  rw [he]
  have hg : aeval z P ≠ 0 := fun h => hz ⟨P, hP, h⟩
  have commute_adjoin_of_commute_pow : P.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
  have h_loc_24255 : P.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  apply associated_eq_of_log_eq
  · simp [hg, commute_adjoin_of_commute_pow]
  · rw [germ_valuation_bound_1 hw P hg k hk hmax, (analytic_germ_valuation hw _).1]
    apply le_antisymm
    · have hle : associated_valuation w (algebraMap (PadicAlgCl p) F (P.coeff k)) ≤
          associated_valuation w (algebraMap (PadicAlgCl p) F (P.coeff m)) :=
        (Finset.le_sup (f := fun n => associated_valuation w (algebraMap (PadicAlgCl p) F (P.coeff n))) hk).trans
          he.le
      have h0 : associated_valuation w (algebraMap (PadicAlgCl p) F (P.coeff k)) ≠ 0 := by
        rw [associated_valuation_eq_bound, Ne, coarsening_eq_zero_iff]
        simp [h_loc_24255]
      have := first_coordinate_mono h0 hle
      rwa [log_associated_valuation, log_associated_valuation, (analytic_germ_valuation hw _).1,
        (analytic_germ_valuation hw _).1] at this
    · exact Real.log_le_log (norm_pos_iff.2 commute_adjoin_of_commute_pow) (hmax m hm)

theorem valuation_mv_eval_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (wed_100 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (h0 : A.coeff 0 = 0) : v (MvPolynomial.aeval x A) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_lt v one_ne_zero
  intro d hd
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) h0
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact has_matrix_derivative_at_ratio (Finsupp.ext h)
  rw [map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => v (x j ^ d j))
    (Finset.mem_univ i)]
  have h1 : v (x i ^ d i) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le' (hx i) hi
  have h2 : ∏ j ∈ Finset.univ.erase i, v (x j ^ d j) ≤ 1 :=
    Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one' (hx j).le _
  have h3 : v (x i ^ d i) * ∏ j ∈ Finset.univ.erase i, v (x j ^ d j) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (wed_100 _ (hA d))) h3

theorem valuation_mv_eval_small {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (wed_100 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : v (MvPolynomial.aeval x A) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_le v
  intro d _
  rw [map_mul, map_prod]
  have h2 : ∏ j, v (x j ^ d j) ≤ 1 :=
    Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one' (hx j).le _
  exact le_trans (mul_le_of_le_one_left' (wed_100 _ (hA d))) h2

theorem valuation_eval_unit_constant {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (wed_100 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (hv1 : ∀ t : PadicAlgCl p, ‖t‖ = 1 → v (algebraMap (PadicAlgCl p) F t) = 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) : v (MvPolynomial.aeval x B) = 1 := by
  have hs : MvPolynomial.aeval x B = algebraMap (PadicAlgCl p) F (B.coeff 0) +
      MvPolynomial.aeval x (B - MvPolynomial.C (B.coeff 0)) := by
    rw [map_sub, MvPolynomial.aeval_C]
    ring
  have hlt : v (MvPolynomial.aeval x (B - MvPolynomial.C (B.coeff 0))) < 1 := by
    apply valuation_mv_eval_bound v wed_100 x hx
    · intro m
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
      split_ifs with h
      · subst h
        simp
      · simpa using hB m
    · simp
  rw [hs, Valuation.map_add_eq_of_lt_left _ (by rwa [hv1 _ hB0]), hv1 _ hB0]

theorem local_section_size_estimate_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z η : F}
    {H : AnalyticLocalSection l D z (0 : PadicAlgCl p)} (hH : H.toFermionicVacuumRelations.AuxiliarySizeBounds η) {w : Valuation F Γ}
    (hw : H.Germ true w) (g : F) (hg : g ∈ exists_column_choice_for_det_product z (0 : PadicAlgCl p) η) : associated_valuation w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  by_cases hg0 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B = 0
  · rw [hg0, map_zero]
    exact zero_le'
  rw [associated_valuation_eq_bound]
  apply le_one_of_log_nonpos_1 (order_coarsening _)
  rw [log_coarsening]
  apply local_section_germ_comparison hw hg0 0
  intro ρ h0 h1
  have wed_100 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => le_one_of_log_nonpos_1 (H.real _ _ _)
      (by rw [H.norm]; exact Real.log_nonpos (norm_nonneg _) ht)
  have hv1 : ∀ t : PadicAlgCl p, ‖t‖ = 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro t ht
    have exc_101 : t ≠ 0 := by
      rintro rfl
      simp at ht
    refine eq_one_of_order_log_zero ?_ (H.real _ _ _) (by rw [H.norm, ht, Real.log_one])
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact exc_101
  have hz : H.v 0 ρ z < 1 := by
    have hg1 := H.pow_dvd_of_mem_sup_span 0 ρ (small_range_zero_center h0 h1) X
    simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
      sub_zero, map_div₀] at hg1
    have h_loc_1999 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) < 1 :=
      lt_one_of_log_neg_2 (by rw [H.norm]; exact Real.log_neg (norm_pos_iff.2 h0) h1)
    have eva_108 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact h0
    rw [div_eq_one_iff_eq eva_108] at hg1
    rwa [hg1]
  have hx : ∀ i, H.v 0 ρ (![z, algebraMap (PadicAlgCl p) F 0 / z, η] i) < 1 := by
    intro i
    fin_cases i
    · simpa using hz
    · simp
    · simpa using hH.small 0 ρ (small_range_zero_center h0 h1)
  have h_lt_65 := valuation_mv_eval_small _ wed_100 _ hx A hA
  have h_loc_21411 := valuation_eval_unit_constant _ wed_100 hv1 _ hx B hB hB0
  rw [map_div₀, h_loc_21411, div_one]
  by_cases h_ne_zero_861 : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) = 0
  · rw [h_ne_zero_861]
    simp [eta_100]
  · refine (first_coordinate_mono h_ne_zero_861 h_lt_65).trans ?_
    simp only [eta_100, one_ne_zero, ↓reduceDIte]
    exact le_of_eq rfl

theorem integral_plane_presentation_criterion (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (z η : F)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hE : IsIntegralPlanePresentation z (0 : PadicAlgCl p) η Φ) (H : AnalyticLocalSection l D z (0 : PadicAlgCl p))
    (hH : H.toFermionicVacuumRelations.AuxiliarySizeBounds η) (w : Valuation F Γ) (hw : H.Germ true w) :
    (∀ t : PadicAlgCl p, eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
        sum_109 (w (algebraMap (PadicAlgCl p) F t)) = 0) ∧
      (∀ P : (PadicAlgCl p)[X], associated_valuation w (aeval z P) =
        P.support.sup fun n => associated_valuation w (algebraMap (PadicAlgCl p) F (P.coeff n))) ∧
      ∀ g ∈ exists_column_choice_for_det_product z (0 : PadicAlgCl p) η, associated_valuation w g ≤ 1 := by
  exact ⟨fun t => analytic_germ_valuation hw t, fun P => germ_valuation_comparison hw hE.free P,
    fun g hg => local_section_size_estimate_1 hH hw g hg⟩

theorem le_one_of_order_zero_log_nonpos_1 {γ : Γ} (ho : sum_109 γ = 0) (hl : eta_100 γ ≤ 0) : γ ≤ 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    rw [← WithZero.coe_one, WithZero.coe_le_coe]
    show Multiplicative.toAdd m ≤ 0
    rw [Prod.Lex.le_iff]
    rcases hl.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨by simpa using h, by simp [ho]⟩

theorem lt_one_of_order_zero_log_neg {γ : Γ} (ho : sum_109 γ = 0) (hl : eta_100 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
    show Multiplicative.toAdd m < 0
    rw [Prod.Lex.lt_iff]
    exact Or.inl (by simpa using hl)

theorem constant_valuation_norm_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hr : ∀ g, sum_109 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, eta_100 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) : v (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  apply le_one_of_order_zero_log_nonpos_1 (hr _)
  rw [hn]
  exact Real.log_nonpos (norm_nonneg _) ht

theorem constant_valuation_strict_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hr : ∀ g, sum_109 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, eta_100 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : ‖t‖ < 1) : v (algebraMap (PadicAlgCl p) F t) < 1 := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · apply lt_one_of_order_zero_log_neg (hr _)
    rw [hn]
    exact Real.log_neg (norm_pos_iff.2 h0) ht

theorem padic_integer_norm_bound {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem local_section_size_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z η : F} (H : AnalyticLocalSection l D z (0 : PadicAlgCl p))
    (hH : H.toFermionicVacuumRelations.AuxiliarySizeBounds η) (κ c₁ c₂ c₃ : PadicAlgCl p) (hκ : ‖κ‖ = 1) (h₁ : ‖c₁‖ ≤ 1)
    (h₂ : ‖c₂‖ ≤ 1) (h₃ : ‖c₃‖ ≤ 1)
    (hDz : D z = algebraMap (PadicAlgCl p) F κ + algebraMap (PadicAlgCl p) F c₁ * z +
      algebraMap (PadicAlgCl p) F c₂ * η + algebraMap (PadicAlgCl p) F c₃ * η ^ 2) :
    H.analytic_local_section_condition_1 := by
  have h_loc_8506 : κ ≠ 0 := by rintro rfl; simp at hκ
  refine ⟨κ, h_loc_8506, fun a ρ hadm => ?_⟩
  rw [if_pos rfl, mul_one]
  have hr := H.real a ρ
  have hn := H.norm a ρ
  have hη : H.v a ρ η < 1 := hH.small a ρ hadm
  have ha : ‖a‖ < 1 := by
    rcases hadm.1 with h | rfl
    · exact h.1
    · simp
  have hle : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => constant_valuation_norm_bound hr hn ht
  have hz : H.v a ρ z < 1 := by
    have hg := H.pow_dvd_of_mem_sup_span a ρ hadm (C ρ * X + C a)
    have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hadm.2.1
    have he : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X + C a) = z := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
      field_simp
      ring
    rw [he] at hg
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 one_ne_zero)]
    intro n _
    apply constant_valuation_strict_bound hr hn
    rw [coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs with h1 h0
    · omega
    · simpa using hadm.2.2.1
    · simpa using ha
    · simp
  have key : D z / algebraMap (PadicAlgCl p) F κ - 1 = algebraMap (PadicAlgCl p) F κ⁻¹ *
      (algebraMap (PadicAlgCl p) F c₁ * z + algebraMap (PadicAlgCl p) F c₂ * η +
        algebraMap (PadicAlgCl p) F c₃ * η ^ 2) := by
    have : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using h_loc_8506
    rw [hDz, map_inv₀]
    field_simp
    ring
  rw [key, map_mul]
  refine Right.mul_lt_one_of_le_of_lt (hle _ (by rw [norm_inv, hκ, inv_one])) ?_
  refine (H.v a ρ).map_add_lt ((H.v a ρ).map_add_lt ?_ ?_) ?_
  · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ h₁) hz
  · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ h₂) hη
  · rw [map_mul, map_pow, pow_two]
    exact Right.mul_lt_one_of_le_of_lt (hle _ h₃) (Right.mul_lt_one_of_le_of_lt hη.le hη)

theorem tate_derivation_y_formula {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hD : TateNormalFormCoordinates D α x y)
    (hx : D x ≠ 0) : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have h := congrArg D hD.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hf := hD.field
  have : D x * (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    rw [hf] at h ⊢
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx)

theorem tate_valuation_extension (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : valuation_extension_condition_12 p l) (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivation D)
    (hE : ∀ i : WittCoordinateLift α, IsIntegralPlanePresentation (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) (witt_lift_equation i))
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i))
    (hP : ∀ i : WittCoordinateLift α, respects_degree_bound (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i)) :
    ∀ i, (H i).analytic_local_section_condition_1 := by
  intro i
  have hx : D x ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := hF.ker x h0
    exact hD.free (hc ▸ isAlgebraic_algebraMap c)
  have hlo_117 := tate_derivation_y_formula hD hx
  have h2n : ‖(2 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast padic_integer_norm_bound (p := p) 2
  have h_loc_12458 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast padic_integer_norm_bound (p := p) 3
  have h_loc_5724 : ‖(6 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast padic_integer_norm_bound (p := p) 6
  cases i with
  | none =>
    have hy : y ≠ 0 := by
      intro hy0
      have h := hD.eq
      rw [hy0] at h
      have hx0 : x = algebraMap (PadicAlgCl p) F 0 := by
        rw [map_zero]
        exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by rw [← h]; ring)
      exact hD.free (hx0 ▸ isAlgebraic_algebraMap 0)
    refine local_section_size_estimate (H none) (hH none) (-1) (-α) (-2) 0 (by simp)
      (by simpa using h1) (by simpa using h2n) (by simp) ?_
    show D (x / y) = _ + _ * (x / y) + _ * y⁻¹ + _ * y⁻¹ ^ 2
    rw [Derivation.leibniz_div, hD.field, hlo_117]
    simp only [map_neg, map_one, map_zero, smul_eq_mul, map_ofNat, zero_mul, add_zero]
    field_simp
    linear_combination 3 * hD.eq
  | some q =>
    obtain ⟨he, ha, hb⟩ := q.out.2
    by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
    · refine local_section_size_estimate (H (some q)) (hH (some q)) (2 * (rep q).2 + α * (rep q).1 + 1)
        α 2 0 hs h1 h2n (by simp) ?_
      simp only [local_parameter, lift_coordinate_factor, if_pos hs]
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hD.field]
      simp only [map_add, map_mul, map_ofNat, map_one, map_zero, zero_mul, add_zero]
      ring
    · have hs' : ‖α * (rep q).2 - 3 * (rep q).1 ^ 2‖ = 1 :=
        (tate_partial_norm_eq_one p α (rep q).1 (rep q).2 h1 h2 he ha hb).resolve_left hs
      refine local_section_size_estimate (H (some q)) (hH (some q)) (3 * (rep q).1 ^ 2 - α * (rep q).2)
        (-α) (6 * (rep q).1) 3 (by rw [← norm_neg, neg_sub]; exact hs') (by simpa using h1)
        (by rw [norm_mul]; exact mul_le_one₀ h_loc_5724 (norm_nonneg _) ha) h_loc_12458 ?_
      simp only [local_parameter, lift_coordinate_factor, if_neg hs]
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hlo_117]
      simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]
      ring

def valuation_element_condition {K F : Type} [Field K] [Field F] [Algebra K F] (W : Valuation F Γ)
    (s : F) : Prop :=
  ∀ P : K[X], W (aeval s P) = P.support.sup fun n => W (algebraMap K F (P.coeff n))

theorem mul_lt_mul_right_of_ne_zero {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c :=
  mul_lt_mul_of_pos_right h (zero_lt_iff.2 hc)

theorem valuation_parameter_property {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {s : F} (hG : valuation_element_condition (K := K) W s) (P : K[X]) (n : ℕ) :
    W (algebraMap K F (P.coeff n)) ≤ W (aeval s P) := by
  by_cases h : P.coeff n = 0
  · simp [h]
  · rw [hG P]
    exact Finset.le_sup (f := fun n => W (algebraMap K F (P.coeff n))) (mem_support_iff.2 h)

theorem valuation_parameter_criterion {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {s : F} (hG : valuation_element_condition (K := K) W s) (r : K) :
    W (s - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hs : W s = 1 := by
    have := hG X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one] at this
    simpa using this
  have he : aeval s (X - C r) = s - algebraMap K F r := by simp
  apply le_antisymm
  · exact (W.map_sub _ _).trans (by rw [hs])
  · apply max_le
    · have := valuation_parameter_property hG (X - C r) 1
      rw [he] at this
      simpa using this
    · have := valuation_parameter_property hG (X - C r) 0
      rw [he] at this
      simpa using this

theorem valuation_aeval_eq_prod_roots {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (W : Valuation F Γ) (s : F) (P : K[X]) :
    W (aeval s P) = W (algebraMap K F P.leadingCoeff) *
      (P.roots.map fun r => W (s - algebraMap K F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  simp [map_multiset_prod, Multiset.map_map]

theorem valuation_field_germ_condition {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {W : Valuation F Γ} {s t : F} (hG : valuation_element_condition (K := K) W s)
    (ht : ∀ r : K, W (t - algebraMap K F r) = max 1 (W (algebraMap K F r))) :
    valuation_element_condition (K := K) W t := by
  intro P
  rw [← hG P, valuation_aeval_eq_prod_roots, valuation_aeval_eq_prod_roots]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  rw [ht, valuation_parameter_criterion hG]

theorem valuation_generator_condition {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {z : F} (hG : valuation_element_condition (K := K) W z) (b : K) (hb : W (algebraMap K F b) ≤ 1)
    (r : K) : W (z + algebraMap K F b - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have he : z + algebraMap K F b - algebraMap K F r = z - algebraMap K F (r - b) := by
    rw [map_sub]; ring
  rw [he, valuation_parameter_criterion hG, map_sub]
  by_cases h : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left h, max_eq_left (W.map_sub_le h hb)]
  · rw [not_le] at h
    rw [W.map_sub_eq_of_lt_left (lt_of_le_of_lt hb h)]

theorem gauss_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hG : valuation_element_condition (K := K) W y)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1) (r : K) :
    W (x - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hy : W y = 1 := by simpa using valuation_parameter_criterion hG 0
  have hx : W x ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h0 : W x ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
    have hb : W (y + algebraMap K F α * x + 1) ≤ W x := by
      refine W.map_add_le (W.map_add_le (by rw [hy]; exact h.le) ?_) (by rw [map_one]; exact h.le)
      rw [map_mul]; exact mul_le_of_le_one_left' hα
    have h3 : W x ^ 3 ≤ W x := by
      rw [← map_pow, ← heq, show y ^ 2 + algebraMap K F α * x * y + y =
        y * (y + algebraMap K F α * x + 1) by ring, map_mul, hy, one_mul]
      exact hb
    have h1 : W x < W x ^ 3 := by
      calc W x = 1 * W x := (one_mul _).symm
        _ < W x * W x := mul_lt_mul_right_of_ne_zero h h0
        _ ≤ W x * W x * W x := le_mul_of_one_le_right' h.le
        _ = W x ^ 3 := by rw [pow_succ, pow_two]
    exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)
  by_cases hr : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left hr]
    apply le_antisymm (W.map_sub_le hx hr)
    by_contra h
    rw [not_le] at h
    have key : aeval y (X ^ 2 + C (α * r + 1) * X - C (r ^ 3)) = (x - algebraMap K F r) *
        (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination heq
    have hei_109 := valuation_parameter_property hG (X ^ 2 + C (α * r + 1) * X - C (r ^ 3)) 2
    rw [key] at hei_109
    have hc : (X ^ 2 + C (α * r + 1) * X - C (r ^ 3) : K[X]).coeff 2 = 1 := by
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      simp
    rw [hc, map_one, map_one] at hei_109
    have hs : W (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y) ≤ 1 :=
        by
      refine W.map_sub_le (W.map_add_le (W.map_add_le ?_ ?_) ?_) ?_
      · rw [map_pow]; exact pow_le_one' hx 2
      · rw [map_mul]; exact mul_le_one' hx hr
      · rw [map_pow]; exact pow_le_one' hr 2
      · rw [map_mul, hy, mul_one]; exact hα
    have : W ((x - algebraMap K F r) *
        (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h
    exact absurd hei_109 (not_le.2 this)
  · rw [not_le] at hr
    rw [max_eq_right hr.le, W.map_sub_eq_of_lt_right (lt_of_le_of_lt hx hr)]

theorem gauss_nonzero_y_bound {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hy0 : y ≠ 0) (hG : valuation_element_condition (K := K) W (x / y))
    (hη : W y⁻¹ ≤ 1) (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hα : W (algebraMap K F α) ≤ 1) (r : K) :
    W (x - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hrel : (x / y) ^ 3 = y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹ := by
    have : (x / y) ^ 3 - (y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹) =
        (x ^ 3 - (y ^ 2 + algebraMap K F α * x * y + y)) / y ^ 3 := by
      field_simp
      ring
    rw [heq, sub_self, zero_div, sub_eq_zero] at this
    exact this
  have hz : W (x / y) = 1 := by simpa using valuation_parameter_criterion hG 0
  have h_le_3447 : W y⁻¹ = 1 := by
    apply le_antisymm hη
    by_contra h
    rw [not_le] at h
    have hb : W (y⁻¹ + 1 + algebraMap K F α * (x / y)) ≤ 1 :=
      W.map_add_le (W.map_add_le hη (by rw [map_one])) (by rw [map_mul, hz, mul_one]; exact hα)
    have : W ((x / y) ^ 3) < 1 := by
      rw [hrel, show y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹ =
        y⁻¹ * (y⁻¹ + 1 + algebraMap K F α * (x / y)) by ring, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) h
    rw [map_pow, hz, one_pow] at this
    exact lt_irrefl _ this
  have hy1 : W y = 1 := by
    rw [map_inv₀] at h_le_3447
    exact inv_eq_one.1 h_le_3447
  have hxe : x - algebraMap K F r = (x / y - algebraMap K F r * y⁻¹) * y := by
    field_simp
  rw [hxe, map_mul, hy1, mul_one]
  by_cases hr : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left hr]
    apply le_antisymm (W.map_sub_le hz.le (by rw [map_mul, h_le_3447, mul_one]; exact hr))
    by_contra h
    rw [not_le] at h
    rcases hr.lt_or_eq with hlt | h1
    · have : W (x / y - algebraMap K F r * y⁻¹ + algebraMap K F r * y⁻¹) < 1 :=
        W.map_add_lt h (by rw [map_mul, h_le_3447, mul_one]; exact hlt)
      rw [sub_add_cancel, hz] at this
      exact lt_irrefl _ this
    · set e := x / y - algebraMap K F r * y⁻¹ with he
      have key : aeval (x / y) (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X) =
          e * (x / y + x / y - e + algebraMap K F r +
            algebraMap K F r * algebraMap K F α * (x / y)) := by
        simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C, map_one, he]
        linear_combination (-(algebraMap K F r) ^ 2) * hrel
      have hei_109 := valuation_parameter_property hG
        (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X) 3
      rw [key] at hei_109
      have hc : (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X : K[X]).coeff 3 = -r ^ 2 := by
        rw [coeff_add, coeff_add, neg_mul, coeff_neg, coeff_C_mul, coeff_C_mul, coeff_C_mul,
          coeff_X_pow, coeff_X_pow, coeff_X]
        simp
      rw [hc, map_neg, W.map_neg, map_pow, map_pow, h1, one_pow] at hei_109
      have hs : W (x / y + x / y - e + algebraMap K F r +
          algebraMap K F r * algebraMap K F α * (x / y)) ≤ 1 := by
        refine W.map_add_le (W.map_add_le (W.map_sub_le (W.map_add_le hz.le hz.le) h.le) hr) ?_
        rw [map_mul, map_mul, hz, mul_one]
        exact mul_le_one' hr hα
      have : W (e * (x / y + x / y - e + algebraMap K F r +
          algebraMap K F r * algebraMap K F α * (x / y))) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h
      exact absurd hei_109 (not_le.2 this)
  · rw [not_le] at hr
    rw [max_eq_right hr.le, W.map_sub_eq_of_lt_right (by rw [map_mul, h_le_3447, mul_one, hz]; exact hr),
      map_mul, h_le_3447, mul_one]

theorem exists_last_maximal_coeff {K : Type} [Field K] (v : Valuation K Γ) (a : K[X]) (m : Γ) (hm : m ≠ 0)
    (ha : (a.support.sup fun n => v (a.coeff n)) = m) :
    ∃ d, v (a.coeff d) = m ∧ (∀ n, v (a.coeff n) ≤ m) ∧ ∀ n, d < n → v (a.coeff n) < m := by
  have hle : ∀ n, v (a.coeff n) ≤ m := by
    intro n
    by_cases h : a.coeff n = 0
    · rw [h, map_zero]; exact zero_le
    · rw [← ha]; exact Finset.le_sup (f := fun n => v (a.coeff n)) (mem_support_iff.2 h)
  have eva_108 : a.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sup_empty] at ha
    exact hm (ha.symm.trans rfl)
  obtain ⟨i, hi, h_loc_23211⟩ := Finset.exists_mem_eq_sup a.support eva_108 (fun n => v (a.coeff n))
  have hS : (a.support.filter fun n => v (a.coeff n) = m).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨hi, h_loc_23211.symm.trans ha⟩⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2, hle, fun n hn => ?_⟩
  rcases (hle n).lt_or_eq with h | h
  · exact h
  · exfalso
    have form_nonneg_of_mem : a.coeff n ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact hm h.symm
    have hmem : n ∈ a.support.filter fun n => v (a.coeff n) = m :=
      Finset.mem_filter.2 ⟨mem_support_iff.2 form_nonneg_of_mem, h⟩
    exact absurd (Finset.le_max' _ n hmem) (not_le.2 hn)

theorem polynomial_coefficient_valuation_bound {K : Type} [Field K] (v : Valuation K Γ) (a b : K[X]) (map_tensor_action_1 combine_algebra_blocks : Γ)
    (parabolic_automorphism_of_scale : map_tensor_action_1 ≠ 0) (hmb : combine_algebra_blocks ≠ 0) (adjoin_bound_of_polynomial_relation pulled_back_operator_condition : ℕ) (harnack_imaginary_part : v (a.coeff adjoin_bound_of_polynomial_relation) = map_tensor_action_1)
    (polynomial_differentiation : ∀ n, v (a.coeff n) ≤ map_tensor_action_1) (analytic_germ_condition_holds : ∀ n, adjoin_bound_of_polynomial_relation < n → v (a.coeff n) < map_tensor_action_1)
    (hb1 : v (b.coeff pulled_back_operator_condition) = combine_algebra_blocks) (hb2 : ∀ n, v (b.coeff n) ≤ combine_algebra_blocks)
    (h_mem_2364 : ∀ n, pulled_back_operator_condition < n → v (b.coeff n) < combine_algebra_blocks) :
    (∀ k, adjoin_bound_of_polynomial_relation + pulled_back_operator_condition < k → v ((a * b).coeff k) < map_tensor_action_1 * combine_algebra_blocks) ∧ v ((a * b).coeff (adjoin_bound_of_polynomial_relation + pulled_back_operator_condition)) = map_tensor_action_1 * combine_algebra_blocks := by
  have h_loc_18716 : ∀ i j, (adjoin_bound_of_polynomial_relation < i ∨ pulled_back_operator_condition < j) → v (a.coeff i * b.coeff j) < map_tensor_action_1 * combine_algebra_blocks := by
    intro i j hij
    rw [map_mul]
    rcases hij with hi | hj
    · calc v (a.coeff i) * v (b.coeff j) ≤ v (a.coeff i) * combine_algebra_blocks := mul_le_mul' le_rfl (hb2 j)
        _ < map_tensor_action_1 * combine_algebra_blocks := mul_lt_mul_right_of_ne_zero (analytic_germ_condition_holds i hi) hmb
    · calc v (a.coeff i) * v (b.coeff j) ≤ map_tensor_action_1 * v (b.coeff j) := mul_le_mul' (polynomial_differentiation i) le_rfl
        _ = v (b.coeff j) * map_tensor_action_1 := mul_comm _ _
        _ < combine_algebra_blocks * map_tensor_action_1 := mul_lt_mul_right_of_ne_zero (h_mem_2364 j hj) parabolic_automorphism_of_scale
        _ = map_tensor_action_1 * combine_algebra_blocks := mul_comm _ _
  constructor
  · intro k hk
    rw [coeff_mul]
    apply v.map_sum_lt (mul_ne_zero parabolic_automorphism_of_scale hmb)
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    apply h_loc_18716
    by_contra h
    push Not at h
    omega
  · rw [coeff_mul]
    have hmem : (adjoin_bound_of_polynomial_relation, pulled_back_operator_condition) ∈ Finset.HasAntidiagonal.antidiagonal (adjoin_bound_of_polynomial_relation + pulled_back_operator_condition) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [v.map_sum_eq_of_lt hmem, map_mul, harnack_imaginary_part, hb1]
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton] at hij
    simp only at hij
    show v (a.coeff i * b.coeff j) < v (a.coeff adjoin_bound_of_polynomial_relation * b.coeff pulled_back_operator_condition)
    rw [map_mul v (a.coeff adjoin_bound_of_polynomial_relation), harnack_imaginary_part, hb1]
    apply h_loc_18716
    rcases lt_trichotomy i adjoin_bound_of_polynomial_relation with h | h | h
    · right; omega
    · exfalso; apply hij.2; rw [Prod.mk.injEq]; omega
    · left; exact h

theorem exists_maximal_quadratic_coeff {K : Type} [Field K] (v : Valuation K Γ) (α : K) (hα : v α ≤ 1)
    (a b : K[X]) (m : Γ) (hm : m ≠ 0) (ha : (a.support.sup fun n => v (a.coeff n)) = m)
    (hb : (b.support.sup fun n => v (b.coeff n)) = m) :
    ∃ k, v ((a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)).coeff k) = m * m := by
  obtain ⟨adjoin_bound_of_polynomial_relation, harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds⟩ := exists_last_maximal_coeff v a m hm ha
  obtain ⟨pulled_back_operator_condition, hb1, hb2, h_mem_2364⟩ := exists_last_maximal_coeff v b m hm hb
  have hcf : ∀ j, (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)).coeff (j + 3) =
      (a * a).coeff (j + 3) - (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3)) -
        (b * b).coeff j := by
    intro j
    rw [coeff_sub, coeff_sub, coeff_X_pow_mul,
      show (C α * X + 1) * (a * b) = C α * (X * (a * b)) + a * b by ring, coeff_add, coeff_C_mul,
      show j + 3 = (j + 2) + 1 from rfl, coeff_X_mul]
  have P := polynomial_coefficient_valuation_bound v a a m m hm hm adjoin_bound_of_polynomial_relation adjoin_bound_of_polynomial_relation harnack_imaginary_part polynomial_differentiation analytic_germ_condition_holds harnack_imaginary_part polynomial_differentiation analytic_germ_condition_holds
  have Q := polynomial_coefficient_valuation_bound v a b m m hm hm adjoin_bound_of_polynomial_relation pulled_back_operator_condition harnack_imaginary_part polynomial_differentiation analytic_germ_condition_holds hb1 hb2 h_mem_2364
  have R := polynomial_coefficient_valuation_bound v b b m m hm hm pulled_back_operator_condition pulled_back_operator_condition hb1 hb2 h_mem_2364 hb1 hb2 h_mem_2364
  rcases le_or_gt (pulled_back_operator_condition + 2) adjoin_bound_of_polynomial_relation with h | h
  · obtain ⟨j, hj⟩ : ∃ j, adjoin_bound_of_polynomial_relation + adjoin_bound_of_polynomial_relation = j + 3 := ⟨adjoin_bound_of_polynomial_relation + adjoin_bound_of_polynomial_relation - 3, by omega⟩
    refine ⟨j + 3, ?_⟩
    rw [hcf]
    have t1 : v ((a * a).coeff (j + 3)) = m * m := by rw [← hj]; exact P.2
    have t2 : v ((a * b).coeff (j + 2)) < m * m := Q.1 _ (by omega)
    have matrix_submodule_bound_combined : v ((a * b).coeff (j + 3)) < m * m := Q.1 _ (by omega)
    have integral_base_of_positive_level : v ((b * b).coeff j) < m * m := R.1 _ (by omega)
    have valuation_of_lie_reduction_1 : v (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3)) < m * m :=
      v.map_add_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) t2) matrix_submodule_bound_combined
    have polynomial_criterion_of_valuation_reduction : v ((a * a).coeff (j + 3) - (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3))) =
        m * m := by rw [v.map_sub_eq_of_lt_left (by rw [t1]; exact valuation_of_lie_reduction_1), t1]
    rw [v.map_sub_eq_of_lt_left (by rw [polynomial_criterion_of_valuation_reduction]; exact integral_base_of_positive_level), polynomial_criterion_of_valuation_reduction]
  · refine ⟨pulled_back_operator_condition + pulled_back_operator_condition + 3, ?_⟩
    rw [hcf]
    have t1 : v ((a * a).coeff (pulled_back_operator_condition + pulled_back_operator_condition + 3)) < m * m := P.1 _ (by omega)
    have t2 : v ((a * b).coeff (pulled_back_operator_condition + pulled_back_operator_condition + 2)) < m * m := Q.1 _ (by omega)
    have matrix_submodule_bound_combined : v ((a * b).coeff (pulled_back_operator_condition + pulled_back_operator_condition + 3)) < m * m := Q.1 _ (by omega)
    have integral_base_of_positive_level : v ((b * b).coeff (pulled_back_operator_condition + pulled_back_operator_condition)) = m * m := R.2
    have valuation_of_lie_reduction_1 : v (α * (a * b).coeff (pulled_back_operator_condition + pulled_back_operator_condition + 2) + (a * b).coeff (pulled_back_operator_condition + pulled_back_operator_condition + 3)) < m * m :=
      v.map_add_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) t2) matrix_submodule_bound_combined
    rw [v.map_sub_eq_of_lt_right (by rw [integral_base_of_positive_level]; exact (v.map_sub _ _).trans_lt (max_lt t1 valuation_of_lie_reduction_1)), integral_base_of_positive_level]

theorem valuation_scalar_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hG : valuation_element_condition (K := K) W x)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1)
    (a b : K[X]) : W (aeval x a + aeval x b * y) = max (W (aeval x a)) (W (aeval x b)) := by
  have hx : W x = 1 := by simpa using valuation_parameter_criterion hG 0
  have hαx : W (algebraMap K F α * x + 1) ≤ 1 :=
    W.map_add_le (by rw [map_mul, hx, mul_one]; exact hα) (by rw [map_one])
  have hy : W y = 1 := by
    have hfac : W y * W (y + (algebraMap K F α * x + 1)) = 1 := by
      rw [← map_mul, show y * (y + (algebraMap K F α * x + 1)) = x ^ 3 by linear_combination heq,
        map_pow, hx, one_pow]
    rcases lt_trichotomy (W y) 1 with h | h | h
    · exfalso
      have : W y * W (y + (algebraMap K F α * x + 1)) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' (W.map_add_le h.le hαx)) h
      rw [hfac] at this
      exact lt_irrefl _ this
    · exact h
    · exfalso
      rw [W.map_add_eq_of_lt_left (lt_of_le_of_lt hαx h)] at hfac
      have h0 : W y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
      have : 1 * W y < W y * W y := mul_lt_mul_right_of_ne_zero h h0
      rw [one_mul, hfac] at this
      exact absurd (lt_trans h this) (lt_irrefl _)
  have h_loc_8880 : W (aeval x b * y) = W (aeval x b) := by rw [map_mul, hy, mul_one]
  rcases lt_trichotomy (W (aeval x a)) (W (aeval x b)) with h | h | h
  · rw [W.map_add_eq_of_lt_right (by rw [h_loc_8880]; exact h), h_loc_8880, max_eq_right h.le]
  · rw [← h, max_self]
    apply le_antisymm (W.map_add_le le_rfl (by rw [h_loc_8880, h]))
    by_contra hlt
    rw [not_le] at hlt
    by_cases hm : W (aeval x a) = 0
    · rw [hm] at hlt; exact not_lt_zero hlt
    have hy' : W (-(algebraMap K F α * x + 1) - y) ≤ 1 :=
      W.map_sub_le (by rw [W.map_neg]; exact hαx) hy.le
    have hN : (aeval x a + aeval x b * y) *
        (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) =
        aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (-(aeval x b * aeval x b)) * heq
    have hA' : W (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) ≤ W (aeval x a) :=
      W.map_add_le le_rfl (by rw [map_mul, ← h]; exact mul_le_of_le_one_right' hy')
    have h_loc_12698 : W (aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b))) <
        W (aeval x a) * W (aeval x a) := by
      rw [← hN, map_mul]
      calc _ ≤ W (aeval x a + aeval x b * y) * W (aeval x a) := mul_le_mul' le_rfl hA'
        _ < W (aeval x a) * W (aeval x a) := mul_lt_mul_right_of_ne_zero hlt hm
    obtain ⟨k, hk⟩ := exists_maximal_quadratic_coeff (W.comap (algebraMap K F)) α hα a b (W (aeval x a)) hm
      (by rw [hG a]; rfl) (by rw [h, hG b]; rfl)
    have := valuation_parameter_property hG (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) k
    rw [← Valuation.comap_apply, hk] at this
    exact absurd h_loc_12698 (not_lt.2 this)
  · rw [W.map_add_eq_of_lt_left (by rw [h_loc_8880]; exact h), max_eq_left h.le]

theorem gauss_valuation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (W : Valuation F Γ)
    {x y : F} {α : K} (hG : valuation_element_condition (K := K) W x)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1)
    (hgen : K⟮x, y⟯ = ⊤) (g : F) :
    ∃ a b c : K[X], aeval x c ≠ 0 ∧ g = (aeval x a + aeval x b * y) / aeval x c := by
  have hg : g ∈ K⟮x, y⟯ := by rw [hgen]; exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction K
    (p := fun g _ => ∃ a b c : K[X], aeval x c ≠ 0 ∧ g = (aeval x a + aeval x b * y) / aeval x c)
    ?_ ?_ ?_ ?_ ?_ hg
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨X, 0, 1, by simp, by simp⟩
    · exact ⟨0, 1, 1, by simp, by simp⟩
  · intro t
    exact ⟨C t, 0, 1, by simp, by simp⟩
  · rintro _ _ _ _ ⟨a1, evr_100, c1, hc1, rfl⟩ ⟨a2, blm_100, c2, nor_101, rfl⟩
    refine ⟨a1 * c2 + a2 * c1, evr_100 * c2 + blm_100 * c1, c1 * c2,
      by rw [map_mul]; exact mul_ne_zero hc1 nor_101, ?_⟩
    rw [div_add_div _ _ hc1 nor_101]
    simp only [map_add, map_mul]
    ring
  · rintro _ _ ⟨a, b, c, hc, rfl⟩
    by_cases h0 : aeval x a + aeval x b * y = 0
    · exact ⟨0, 0, 1, by simp, by rw [h0, zero_div, inv_zero]; simp⟩
    have heq' : (-(algebraMap K F α * x + 1) - y) ^ 2 +
        algebraMap K F α * x * (-(algebraMap K F α * x + 1) - y) +
        (-(algebraMap K F α * x + 1) - y) = x ^ 3 := by linear_combination heq
    have eva_108 : aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y) ≠ 0 := by
      intro h'
      have hc := valuation_scalar_comparison hG heq' hα a b
      rw [h', map_zero] at hc
      have hA : aeval x a = 0 := (W.zero_iff).1 (le_antisymm (hc ▸ le_max_left _ _) zero_le)
      have hB : aeval x b = 0 := (W.zero_iff).1 (le_antisymm (hc ▸ le_max_right _ _) zero_le)
      apply h0
      rw [hA, hB, zero_mul, add_zero]
    have hN : (aeval x a + aeval x b * y) *
        (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) =
        aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (-(aeval x b * aeval x b)) * heq
    refine ⟨c * a - c * b * (C α * X + 1), -(c * b),
      a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b),
      by rw [← hN]; exact mul_ne_zero h0 eva_108, ?_⟩
    rw [← hN, inv_div]
    rw [div_eq_div_iff h0 (mul_ne_zero h0 eva_108)]
    simp only [map_sub, map_add, map_mul, map_neg, aeval_X, aeval_C, map_one]
    ring
  · rintro _ _ _ _ ⟨a1, evr_100, c1, hc1, rfl⟩ ⟨a2, blm_100, c2, nor_101, rfl⟩
    refine ⟨a1 * a2 + evr_100 * blm_100 * X ^ 3, a1 * blm_100 + a2 * evr_100 - evr_100 * blm_100 * (C α * X + 1), c1 * c2,
      by rw [map_mul]; exact mul_ne_zero hc1 nor_101, ?_⟩
    rw [div_mul_div_comm]
    congr 1
    · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (aeval x evr_100 * aeval x blm_100) * heq
    · rw [map_mul]

theorem associated_valuation_bounded_on_unit_ball (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (h : ∀ t : PadicAlgCl p, eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) (ht : ‖t‖ ≤ 1) : associated_valuation w (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  rw [associated_valuation_eq_bound]
  by_cases h0 : t = 0
  · simp [h0]
  have eva_108 : w (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simp [h0]
  have hl := h t
  induction hγ : w (algebraMap (PadicAlgCl p) F t) using WithZero.recZeroCoe with
  | zero => exact absurd hγ eva_108
  | coe m =>
    rw [hγ] at hl
    simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    rw [lex_value_decomposition, show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
      Prod.Lex.toLex_le_toLex]
    have : Real.log ‖t‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) ht
    rcases this.lt_or_eq with h1 | h1
    · exact Or.inl (by rw [hl]; exact h1)
    · exact Or.inr ⟨by rw [hl]; exact h1, le_rfl⟩

theorem valuation_compare_on_constants (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w w' : Valuation F Γ)
    (h : ∀ t : PadicAlgCl p, eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (h' : ∀ t : PadicAlgCl p, eta_100 (w' (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) :
    associated_valuation w (algebraMap (PadicAlgCl p) F t) = associated_valuation w' (algebraMap (PadicAlgCl p) F t) := by
  rw [associated_valuation_eq_bound, associated_valuation_eq_bound]
  exact vanishing_bound_eq_of_equal_weight (by simp) (by rw [h t, h' t])

theorem tate_extension_estimate (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : valuation_extension_condition_12 p l) (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivation D)
    (hE : ∀ i : WittCoordinateLift α, IsIntegralPlanePresentation (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) (witt_lift_equation i))
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i))
    (hP : ∀ i : WittCoordinateLift α, respects_degree_bound (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i))
    (w : WittCoordinateLift α → Valuation F Γ) (hw : ∀ i : WittCoordinateLift α, (H i).Germ true (w i)) (hwa : ∀ i : WittCoordinateLift α, WeightedFiberEstimate p (w i) ((H i).δ 0))
    (hwv : ∀ (i : WittCoordinateLift α) g, ∃ t : PadicAlgCl p, eta_100 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : WittCoordinateLift α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ i j g, eta_100 (w i g) = eta_100 (w j g) := by
  intro i j g
  have h_loc_108 := fun i : WittCoordinateLift α => integral_plane_presentation_criterion p F D l (local_parameter x y i) (lift_coordinate_factor x y i) (witt_lift_equation i) (hE i) (H i)
    (hH i) (w i) (hw i)
  have hcst : ∀ i t, eta_100 (w i (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun i t => ((h_loc_108 i).1 t).1
  have h_le_1673 : ∀ i, associated_valuation (w i) (algebraMap (PadicAlgCl p) F α) ≤ 1 :=
    fun i => associated_valuation_bounded_on_unit_ball p (w i) (hcst i) α h1
  have hy0 : y ≠ 0 := (tate_coordinates_transcendental p F D α x y hD).1
  have h_ne_zero_1114 : ∀ i : WittCoordinateLift α, valuation_element_condition (K := PadicAlgCl p) (associated_valuation (w i)) x := by
    rintro (_ | q)
    · have hG : valuation_element_condition (K := PadicAlgCl p) (associated_valuation (w none)) (x / y) := (h_loc_108 none).2.1
      have hη : associated_valuation (w none) y⁻¹ ≤ 1 := by
        refine (h_loc_108 none).2.2 (lift_coordinate_factor x y (none : WittCoordinateLift α))
          ⟨MvPolynomial.X 2, 1, fun m => ?_, fun m => ?_, by simp, by simp [lift_coordinate_factor]⟩
        · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
        · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
      exact valuation_field_germ_condition hG (gauss_nonzero_y_bound hy0 hG hη hD.eq (h_le_1673 none))
    · have hG := (h_loc_108 (some q)).2.1
      by_cases hq : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · have e : local_parameter x y (some q : WittCoordinateLift α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
          simp [local_parameter, hq]
        rw [e] at hG
        refine valuation_field_germ_condition hG (fun r => ?_)
        have := valuation_generator_condition hG (rep q).1
          (associated_valuation_bounded_on_unit_ball p (w (some q)) (hcst _) _ q.out.2.2.1) r
        rwa [sub_add_cancel] at this
      · have e : local_parameter x y (some q : WittCoordinateLift α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
          simp [local_parameter, hq]
        rw [e] at hG
        have h_loc_7876 : valuation_element_condition (K := PadicAlgCl p) (associated_valuation (w (some q))) y := by
          refine valuation_field_germ_condition hG (fun r => ?_)
          have := valuation_generator_condition hG (rep q).2
            (associated_valuation_bounded_on_unit_ball p (w (some q)) (hcst _) _ q.out.2.2.2) r
          rwa [sub_add_cancel] at this
        exact valuation_field_germ_condition h_loc_7876 (gauss_coordinate_bound h_loc_7876 hD.eq (h_le_1673 _))
  obtain ⟨a, b, c, hc, rfl⟩ :=
    gauss_valuation_estimate (associated_valuation (w none)) (h_ne_zero_1114 none) hD.eq (h_le_1673 none) hD.gen g
  have hP : ∀ (k : WittCoordinateLift α) (P : (PadicAlgCl p)[X]),
      associated_valuation (w k) (aeval x P) = associated_valuation (w none) (aeval x P) := by
    intro k P
    rw [h_ne_zero_1114 k P, h_ne_zero_1114 none P]
    exact Finset.sup_congr rfl
      (fun n _ => valuation_compare_on_constants p (w k) (w none) (hcst k) (hcst none) _)
  rw [← log_associated_valuation (w i), ← log_associated_valuation (w j), Valuation.map_div, Valuation.map_div,
    valuation_scalar_comparison (h_ne_zero_1114 i) hD.eq (h_le_1673 i), valuation_scalar_comparison (h_ne_zero_1114 j) hD.eq (h_le_1673 j),
    hP i a, hP i b, hP i c, hP j a, hP j b, hP j c]

theorem finite_support_finsum_exchange {I A : Type} (S : Set A) (f : I → ℤ) (e : I → A → ℤ)
    (hloc : ∀ i, {a | a ∈ S ∧ e i a ≠ 0}.Finite ∧ f i = ∑ᶠ (a : A) (_ : a ∈ S), e i a)
    (h_loc_3201 : {q : I × A | q.2 ∈ S ∧ e q.1 q.2 ≠ 0}.Finite ∧
      ∑ᶠ (q : I × A) (_ : q.2 ∈ S), e q.1 q.2 = 0) :
    {i | f i ≠ 0}.Finite ∧ ∑ᶠ i, f i = 0 := by
  set E : I × A → ℤ := fun q => if q.2 ∈ S then e q.1 q.2 else 0 with hE
  have hsupp : Function.support E = {q : I × A | q.2 ∈ S ∧ e q.1 q.2 ≠ 0} := by
    ext q
    simp only [Function.mem_support, hE, Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  have hfin : (Function.support E).Finite := by rw [hsupp]; exact h_loc_3201.1
  have hf : ∀ i, f i = ∑ᶠ a, E (i, a) := by
    intro i
    rw [(hloc i).2]
    refine finsum_congr fun a => ?_
    rw [finsum_eq_if]
  constructor
  · refine (hfin.image Prod.fst).subset fun i hi => ?_
    have eva_108 : ∑ᶠ a, E (i, a) ≠ 0 := by rw [← hf i]; exact hi
    by_contra hno
    apply eva_108
    refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    by_contra ha
    exact hno ⟨(i, a), ha, rfl⟩
  · have h1 : ∑ᶠ i, f i = ∑ᶠ (i : I) (a : A), E (i, a) := finsum_congr hf
    rw [h1, ← finsum_curry E hfin]
    rw [← h_loc_3201.2]
    refine finsum_congr fun q => ?_
    rw [finsum_eq_if]

theorem tate_local_parameter_sections (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p)
    (x y : F) (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p))
    (w : WittCoordinateLift α → Valuation F Γ)
    (hloc : ∀ (i : WittCoordinateLift α) (g : F), g ≠ 0 →
      {a : PadicAlgCl p | GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ sum_109 ((H i).u a g) ≠ 0}.Finite ∧
        sum_109 (w i g) = ∑ᶠ (a : PadicAlgCl p) (_ : GeneratedFunctionAlgebra (0 : PadicAlgCl p) a), sum_109 ((H i).u a g))
    (h_loc_3201 : ∀ g : F, g ≠ 0 →
      {q : WittCoordinateLift α × PadicAlgCl p | GeneratedFunctionAlgebra (0 : PadicAlgCl p) q.2 ∧ sum_109 ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : WittCoordinateLift α × PadicAlgCl p) (_ : GeneratedFunctionAlgebra (0 : PadicAlgCl p) q.2), sum_109 ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | sum_109 (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, sum_109 (w i g) = 0 := by
  intro g
  by_cases hg : g = 0
  · subst hg
    have h0 : sum_109 (0 : Γ) = 0 := by simp [sum_109]
    simp [h0]
  · exact finite_support_finsum_exchange {a : PadicAlgCl p | GeneratedFunctionAlgebra (0 : PadicAlgCl p) a} (fun i => sum_109 (w i g))
      (fun i a => sum_109 ((H i).u a g)) (fun i => hloc i g hg) (h_loc_3201 g hg)

theorem one_real_and_order_zero : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  show eta_100 (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ)))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 ∧
    sum_109 (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ)))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0
  simp [eta_100, sum_109]

theorem eq_one_of_log_order_zero {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, hl, ho]

theorem lt_one_of_order_pos_4 {γ : Γ} (hl : eta_100 γ = 0) (ho : 0 < sum_109 γ) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨hl, by omega⟩

theorem log_monotone_1 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := WithZero.coe_le_coe.1 h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem coordinates_mul_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (a * b) = eta_100 a + eta_100 b ∧ sum_109 (a * b) = sum_109 a + sum_109 b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd rfl hb
    | coe n =>
      rw [← WithZero.coe_mul]
      simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul,
        ofLex_add, Prod.fst_add, Prod.snd_add]
      constructor <;> first | trivial | ring | simp | (simp; ring)

theorem lex_coordinates_inv (a : Γ) : eta_100 a⁻¹ = -eta_100 a ∧ sum_109 a⁻¹ = -sum_109 a := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [eta_100, sum_109]
  | coe m =>
    rw [← WithZero.coe_inv]
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_inv,
      ofLex_neg, Prod.fst_neg, Prod.snd_neg]
    constructor <;> first | trivial | rfl | ring | simp

theorem coordinates_prod (s : Multiset Γ) (hs : ∀ γ ∈ s, γ ≠ 0) :
    s.prod ≠ 0 ∧ eta_100 s.prod = (s.map eta_100).sum ∧ sum_109 s.prod = (s.map sum_109).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using one_real_and_order_zero
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, h1, h2⟩ := ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons]
    obtain ⟨e1, e2⟩ := coordinates_mul_2 ha h0
    exact ⟨mul_ne_zero ha h0, by rw [e1, h1], by rw [e2, h2]⟩

theorem padic_valuation_aeval_roots {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z : F) (P : (PadicAlgCl p)[X]) :
    v (aeval z P) = v (algebraMap (PadicAlgCl p) F P.leadingCoeff) *
      (P.roots.map fun r => v (z - algebraMap (PadicAlgCl p) F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, aeval_C, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

theorem sum_indicator_eq_count_1 {K : Type} [DecidableEq K] (a : K) (s : Multiset K) :
    (s.map fun r => if r = a then (1 : ℤ) else 0).sum = (s.count a : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem padic_place_constant_eq_one_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u)
    {c : PadicAlgCl p} (hc : c ≠ 0) : u (algebraMap (PadicAlgCl p) F c) = 1 :=
  eq_one_of_log_order_zero ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem order_linear_factor_at_point {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : sum_109 (u (z - algebraMap (PadicAlgCl p) F a)) = 1) (r : PadicAlgCl p) :
    u (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      sum_109 (u (z - algebraMap (PadicAlgCl p) F r)) = if r = a then 1 else 0 := by
  by_cases hr : r = a
  · subst hr
    refine ⟨fun h => ?_, by simp [ha]⟩
    rw [h] at ha
    simp [sum_109] at ha
  · have hc := padic_place_constant_eq_one_2 hu (sub_ne_zero.2 (Ne.symm hr))
    have hlt : u (z - algebraMap (PadicAlgCl p) F a) < u (algebraMap (PadicAlgCl p) F (a - r)) := by
      rw [hc]
      exact lt_one_of_order_pos_4 (hu.1 _) (by rw [ha]; norm_num)
    have he : z - algebraMap (PadicAlgCl p) F r =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - r) := by
      rw [map_sub]; ring
    rw [he, Valuation.map_add_eq_of_lt_right _ hlt, hc]
    simp [hr, one_real_and_order_zero.2]

theorem order_polynomial_at_point {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : sum_109 (u (z - algebraMap (PadicAlgCl p) F a)) = 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    u (aeval z P) ≠ 0 ∧ sum_109 (u (aeval z P)) = (P.roots.count a : ℤ) := by
  rw [padic_valuation_aeval_roots]
  have hc : u (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := coordinates_prod (P.roots.map fun r => u (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (order_linear_factor_at_point hu z a ha r).1)
  obtain ⟨_, e2⟩ := coordinates_mul_2 hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e2, hm.2.2, hu.2, zero_add, Multiset.map_map, ← sum_indicator_eq_count_1]
  congr 1
  exact Multiset.map_congr rfl fun r _ => (order_linear_factor_at_point hu z a ha r).2

theorem linear_factor_radius_value {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : FermionicVacuumRelations D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (h_le_5827 : ‖ρ‖ < 1)
    (r : PadicAlgCl p) :
    H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      eta_100 (H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r)) = Real.log (max ‖ρ‖ ‖r‖) := by
  have hA : SmallRangeSequence (0 : PadicAlgCl p) 0 ρ := ⟨Or.inr rfl, hρ, h_le_5827, by simpa [norm_pos_iff] using hρ⟩
  have hg := H.pow_dvd_of_mem_sup_span 0 ρ hA (C ρ * X - C r)
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have hl : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X - C r) = z - algebraMap (PadicAlgCl p) F r := by
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    rw [mul_div_cancel₀ _ hι]
  rw [hl] at hg
  have exists_weighted_homogeneous_monic_relation : (C ρ * X - C r).natDegree < 2 := by
    have : (C ρ * X - C r).natDegree ≤ 1 := by compute_degree
    omega
  have hsup : (C ρ * X - C r).support.sup
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ⊔ H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n hn
      have hn2 := Finset.mem_range.1 (supp_subset_range exists_weighted_homogeneous_monic_relation hn)
      interval_cases n <;> simp
    · apply sup_le
      · by_cases hr : r = 0
        · simp [hr]
        · have h0 : (0 : ℕ) ∈ (C ρ * X - C r).support := by
            rw [Polynomial.mem_support_iff]; simp [hr]
          have := Finset.le_sup
            (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h0
          simpa using this
      · have h1 : (1 : ℕ) ∈ (C ρ * X - C r).support := by
          rw [Polynomial.mem_support_iff]; simp [hρ]
        have := Finset.le_sup
          (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h1
        simpa using this
  rw [hsup] at hg
  rw [hg]
  have h_lt_581 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 hι
  have h_lt_112 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  refine ⟨ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_lt_581) le_sup_right), ?_⟩
  by_cases hr : r = 0
  · subst hr
    simp [H.norm]
  · have h_loc_24420 : 0 < ‖r‖ := norm_pos_iff.2 hr
    have h_loc_306 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (neg_ne_zero.2 hr))
    rcases le_total (H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)))
      (H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) with h | h
    · rw [sup_eq_right.2 h, H.norm]
      have h' := log_monotone_1 h_loc_306 h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_left ((Real.log_le_log_iff h_loc_24420 h_lt_112).1 h')]
    · rw [sup_eq_left.2 h, H.norm, norm_neg]
      have h' := log_monotone_1 h_lt_581 h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_right ((Real.log_le_log_iff h_lt_112 h_loc_24420).1 h')]

theorem polynomial_radius_value {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : FermionicVacuumRelations D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (h_le_5827 : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    H.v 0 ρ (aeval z P) ≠ 0 ∧ eta_100 (H.v 0 ρ (aeval z P)) =
      Real.log ‖P.leadingCoeff‖ + (P.roots.map fun r => Real.log (max ‖ρ‖ ‖r‖)).sum := by
  rw [padic_valuation_aeval_roots]
  have hc : H.v 0 ρ (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := coordinates_prod
    (P.roots.map fun r => H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (linear_factor_radius_value H ρ hρ h_le_5827 r).1)
  obtain ⟨e1, _⟩ := coordinates_mul_2 hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e1, hm.2.1, H.norm, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun r _ => (linear_factor_radius_value H ρ hρ h_le_5827 r).2

theorem sum_log_max_split {K : Type} [NormedField K] (s : Multiset K) (R : ℝ) (hR1 : R < 1)
    (hs : ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ < R) :
    (s.map fun r => Real.log (max R ‖r‖)).sum =
      ((s.filter fun r => ‖r‖ < 1).card : ℝ) * Real.log R +
        ((s.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (fun r => ‖r‖ < 1) s]
  rw [Multiset.map_add, Multiset.sum_add]
  congr 1
  · rw [Multiset.map_congr rfl (g := fun _ => Real.log R) (fun r hr => by
        have h := Multiset.mem_filter.1 hr
        rw [max_eq_left (hs r h.1 h.2).le])]
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
    have h := Multiset.mem_filter.1 hr
    rw [max_eq_right (by linarith [not_lt.1 h.2])]

theorem exists_bound_norm_lt_one {K : Type} [NormedField K] (s : Multiset K) :
    ∃ t : ℝ, t < 1 ∧ ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ ≤ t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by norm_num, by simp⟩
  | cons b s ih =>
    obtain ⟨t, ht, polynomial_criterion_of_level_bounds⟩ := ih
    by_cases hb : ‖b‖ < 1
    · refine ⟨max t ‖b‖, max_lt ht hb, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact le_max_right _ _
      · exact (polynomial_criterion_of_level_bounds r hr hr1).trans (le_max_left _ _)
    · refine ⟨t, ht, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact absurd hr1 hb
      · exact polynomial_criterion_of_level_bounds r hr hr1

theorem exists_two_norms_below_one (p : ℕ) [Fact p.Prime] (t : ℝ) (ht : t < 1) :
    ∃ ρ₁ ρ₂ : PadicAlgCl p, ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧ t < ‖ρ₁‖ ∧ ‖ρ₁‖ < ‖ρ₂‖ ∧ ‖ρ₂‖ < 1 := by
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hp0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (max_lt ht (by norm_num : (0 : ℝ) < 1))
  have form_nonneg_of_mem : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn; linarith
    · exact h
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) form_nonneg_of_mem
  have h_loc_24594 : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hρ]
  have h_lt_505 : ρ ≠ 0 := by
    rintro rfl; rw [zero_pow form_nonneg_of_mem.ne'] at hρ; exact hp0 hρ.symm
  have h_lt_112 : 0 < ‖ρ‖ := norm_pos_iff.2 h_lt_505
  have h_le_5827 : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ n := one_le_pow₀ (not_lt.1 h)
    linarith
  have h_loc_15463 : max t 0 < ‖ρ‖ := by
    by_contra h
    have : ‖ρ‖ ^ n ≤ (max t 0) ^ n := pow_le_pow_left₀ h_lt_112.le (not_lt.1 h) n
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (by norm_num : 0 < 2)
  have h_loc_5199 : ‖σ‖ ^ 2 = ‖ρ‖ := by rw [← norm_pow, hσ]
  have h_le_6533 : σ ≠ 0 := by
    rintro rfl; rw [zero_pow (by norm_num)] at hσ; exact h_lt_505 hσ.symm
  have h_lt_439 : 0 < ‖σ‖ := norm_pos_iff.2 h_le_6533
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, h_lt_505, h_le_6533, lt_of_le_of_lt (le_max_left _ _) h_loc_15463, by nlinarith, hσ1⟩

theorem finsum_count_eq_card {K : Type} (s : Multiset K) : ∑ᶠ a, (s.count a : ℤ) = s.card := by
  rw [finsum_eq_sum_of_support_subset _ (s := s.toFinset) (by
    intro a ha
    rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
    exact Multiset.mem_toFinset.2 ha)]
  rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]

theorem local_section_germ_estimate_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : AnalyticLocalSection l D z (0 : PadicAlgCl p)) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : g ≠ 0) :
    {a : PadicAlgCl p | GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ sum_109 (H.u a g) ≠ 0}.Finite ∧
      sum_109 (w g) = ∑ᶠ (a : PadicAlgCl p) (_ : GeneratedFunctionAlgebra (0 : PadicAlgCl p) a), sum_109 (H.u a g) := by
  obtain ⟨P, Q, wed_100, hu⟩ := H.split g hg
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_ne_zero_861 : SmallRangeSequence (0 : PadicAlgCl p) 0 (p : PadicAlgCl p) :=
    ⟨Or.inr rfl, hp0, hp1, by simpa [norm_pos_iff] using hp0⟩
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have h := wed_100 0 _ h_ne_zero_861
    rw [h0] at h
    simp at h
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have h := wed_100 0 _ h_ne_zero_861
    rw [h0] at h
    simp at h
  have hP : P ≠ 0 := fun h => hPz (by simp [h])
  have hQ : Q ≠ 0 := fun h => hQz (by simp [h])
  have hgk : g = g * aeval z Q / aeval z P * aeval z P * (aeval z Q)⁻¹ := by
    field_simp
  have h_loc_11950 : ∀ a, GeneratedFunctionAlgebra (0 : PadicAlgCl p) a →
      sum_109 (H.u a g) = (P.roots.count a : ℤ) - Q.roots.count a := by
    intro a ha
    obtain ⟨mat_106, hz⟩ := H.place a ha
    obtain ⟨t, ht, hut⟩ := hu a ha
    have h1t : (1 + t) ≠ 0 := by
      intro h
      have : t = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc := padic_place_constant_eq_one_2 mat_106 h1t
    have val_151 : H.u a (g * aeval z Q / aeval z P) = 1 := by
      have he : g * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (g * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact hut), hc]
    obtain ⟨h_mem_1963, h_loc_10913⟩ := order_polynomial_at_point mat_106 z a hz P hP
    obtain ⟨h_loc_10099, h_loc_1754⟩ := order_polynomial_at_point mat_106 z a hz Q hQ
    rw [hgk, map_mul, map_mul, map_inv₀, val_151, one_mul,
      (coordinates_mul_2 h_mem_1963 (inv_ne_zero h_loc_10099)).2, (lex_coordinates_inv _).2, h_loc_10913, h_loc_1754]
    ring
  have hIn : ∀ a : PadicAlgCl p, GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ↔ ‖a‖ < 1 := by
    intro a; simp [GeneratedFunctionAlgebra]
  refine ⟨?_, ?_⟩
  · refine (Multiset.toFinset (P.roots + Q.roots)).finite_toSet.subset ?_
    rintro a ⟨ha, eva_108⟩
    rw [h_loc_11950 a ha] at eva_108
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add]
    by_contra hno
    push_neg at hno
    apply eva_108
    rw [Multiset.count_eq_zero.2 hno.1, Multiset.count_eq_zero.2 hno.2]
    simp
  ·
    set P' := P.roots.filter fun r => ‖r‖ < 1 with hP'
    set Q' := Q.roots.filter fun r => ‖r‖ < 1 with hQ'
    have hsum : ∑ᶠ (a : PadicAlgCl p) (_ : GeneratedFunctionAlgebra (0 : PadicAlgCl p) a), sum_109 (H.u a g) =
        (P'.card : ℤ) - Q'.card := by
      have h1 : ∑ᶠ (a : PadicAlgCl p) (_ : GeneratedFunctionAlgebra (0 : PadicAlgCl p) a), sum_109 (H.u a g) =
          ∑ᶠ a : PadicAlgCl p, ((P'.count a : ℤ) - Q'.count a) := by
        refine finsum_congr fun a => ?_
        rw [finsum_eq_if, hP', hQ', Multiset.count_filter, Multiset.count_filter]
        by_cases ha : GeneratedFunctionAlgebra (0 : PadicAlgCl p) a
        · rw [if_pos ha, h_loc_11950 a ha, if_pos ((hIn a).1 ha), if_pos ((hIn a).1 ha)]
        · rw [if_neg ha, if_neg (fun h => ha ((hIn a).2 h)), if_neg (fun h => ha ((hIn a).2 h))]
          simp
      have hfin : ∀ s : Multiset (PadicAlgCl p),
          (Function.support fun a => (s.count a : ℤ)).Finite := by
        intro s
        refine s.toFinset.finite_toSet.subset ?_
        intro a ha
        rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
        exact Multiset.mem_toFinset.2 ha
      rw [h1, finsum_sub_distrib (hfin P') (hfin Q'), finsum_count_eq_card,
        finsum_count_eq_card]
    rw [hsum]
    obtain ⟨tendsto_inv_pow_at_top_zero, hr0, h_loc_18476⟩ := hw.2 g hg
    obtain ⟨eval_annihilator_eq_zero_iff, htP, h_loc_6248⟩ := exists_bound_norm_lt_one P.roots
    obtain ⟨etale_solution_of_mem_span_pow_mul, h_loc_8926, h_mem_229⟩ := exists_bound_norm_lt_one Q.roots
    obtain ⟨ρ₁, ρ₂, h1, h2, mem_base_of_mem_dvr_localizations, h12, h21⟩ :=
      exists_two_norms_below_one p (max tendsto_inv_pow_at_top_zero (max eval_annihilator_eq_zero_iff etale_solution_of_mem_span_pow_mul)) (max_lt hr0 (max_lt htP h_loc_8926))
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → max tendsto_inv_pow_at_top_zero (max eval_annihilator_eq_zero_iff etale_solution_of_mem_span_pow_mul) < ‖ρ‖ → ‖ρ‖ < 1 →
        eta_100 (w g) + sum_109 (w g) * Real.log ‖ρ‖ =
          (Real.log ‖P.leadingCoeff‖ +
              ((P.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) -
            (Real.log ‖Q.leadingCoeff‖ +
              ((Q.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) +
            ((P'.card : ℝ) - Q'.card) * Real.log ‖ρ‖ := by
      intro ρ hρ h_loc_15463 h_le_5827
      have hA : SmallRangeSequence (0 : PadicAlgCl p) 0 ρ :=
        ⟨Or.inr rfl, hρ, h_le_5827, by simpa [norm_pos_iff] using hρ⟩
      have hG := h_loc_18476 ρ hA (by simp; exact lt_of_le_of_lt (le_max_left _ _) h_loc_15463)
      simp only [if_true] at hG
      rw [← hG]
      have val_151 : H.v 0 ρ (g * aeval z Q / aeval z P) = 1 := by
        have := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1) (y := g * aeval z Q / aeval z P)
          (by rw [map_one]; exact wed_100 0 ρ hA)
        rw [this, map_one]
      obtain ⟨h_mem_1963, hPl⟩ := polynomial_radius_value H.toFermionicVacuumRelations ρ hρ h_le_5827 P hP
      obtain ⟨h_loc_10099, hQl⟩ := polynomial_radius_value H.toFermionicVacuumRelations ρ hρ h_le_5827 Q hQ
      rw [hgk, map_mul, map_mul, map_inv₀, val_151, one_mul,
        (coordinates_mul_2 h_mem_1963 (inv_ne_zero h_loc_10099)).1, (lex_coordinates_inv _).1, hPl, hQl,
        sum_log_max_split P.roots ‖ρ‖ h_le_5827
          (fun r hr hr1 => lt_of_le_of_lt (h_loc_6248 r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h_loc_15463)),
        sum_log_max_split Q.roots ‖ρ‖ h_le_5827
          (fun r hr hr1 => lt_of_le_of_lt (h_mem_229 r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h_loc_15463))]
      ring
    have shifted_commutator_sandwich_eq_zero := key ρ₁ h1 mem_base_of_mem_dvr_localizations (h12.trans h21)
    have mul_106 := key ρ₂ h2 (mem_base_of_mem_dvr_localizations.trans h12) h21
    have hL : Real.log ‖ρ₁‖ < Real.log ‖ρ₂‖ := Real.log_lt_log (norm_pos_iff.2 h1) h12
    have finite_criterion_of_specialization : (sum_109 (w g) : ℝ) = (P'.card : ℝ) - Q'.card := by
      have e : ((sum_109 (w g) : ℝ) - ((P'.card : ℝ) - Q'.card)) *
          (Real.log ‖ρ₂‖ - Real.log ‖ρ₁‖) = 0 := by
        linear_combination mul_106 - shifted_commutator_sandwich_eq_zero
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · linarith
    exact_mod_cast finite_criterion_of_specialization

theorem local_parameter_family_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p))
    (w : WittCoordinateLift α → Valuation F Γ) (hw : ∀ i : WittCoordinateLift α, (H i).Germ true (w i))
    (h_loc_3201 : ∀ g : F, g ≠ 0 →
      {q : WittCoordinateLift α × PadicAlgCl p | GeneratedFunctionAlgebra (0 : PadicAlgCl p) q.2 ∧ sum_109 ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : WittCoordinateLift α × PadicAlgCl p) (_ : GeneratedFunctionAlgebra (0 : PadicAlgCl p) q.2), sum_109 ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | sum_109 (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, sum_109 (w i g) = 0 :=
  tate_local_parameter_sections p F D l α x y H w (fun i g hg => local_section_germ_estimate_1 (H i) (w i) (hw i) g hg)
    h_loc_3201

theorem local_parameter_family_comparison (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p))
    (hinj : ∀ (i j : WittCoordinateLift α) (a b : PadicAlgCl p), GeneratedFunctionAlgebra (0 : PadicAlgCl p) a →
      GeneratedFunctionAlgebra (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b)
    (szp_100 : ∀ u : Valuation F Γ, Place_1 (PadicAlgCl p) u → (∃ g, sum_109 (u g) ≠ 0) →
      ∃ (i : WittCoordinateLift α) (a : PadicAlgCl p), GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (exists_weighted_homogeneous_monic_relation : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, Place_1 (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, sum_109 (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, Place_1 (PadicAlgCl p) v → (∃ f, sum_109 (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | sum_109 (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, sum_109 (u t g) = 0) :
    ∀ g : F, g ≠ 0 →
      {q : WittCoordinateLift α × PadicAlgCl p | GeneratedFunctionAlgebra (0 : PadicAlgCl p) q.2 ∧ sum_109 ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : WittCoordinateLift α × PadicAlgCl p) (_ : GeneratedFunctionAlgebra (0 : PadicAlgCl p) q.2), sum_109 ((H q.1).u q.2 g) = 0 := by
  intro g hg
  have hd := exists_weighted_homogeneous_monic_relation {q : WittCoordinateLift α × PadicAlgCl p // GeneratedFunctionAlgebra (0 : PadicAlgCl p) q.2}
    (fun t => (H t.1.1).u t.1.2) (fun t => ((H t.1.1).place t.1.2 t.2).1)
    (fun t => ⟨_, ((H t.1.1).place t.1.2 t.2).2⟩)
    (by
      rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ h
      obtain ⟨rfl, rfl⟩ := hinj i j a b ha hb h
      rfl)
    (by
      intro v wed_100 eva_108
      obtain ⟨i, a, ha, h⟩ := szp_100 v wed_100 eva_108
      exact ⟨⟨(i, a), ha⟩, h⟩)
    g hg
  refine ⟨?_, ?_⟩
  · refine (hd.1.image Subtype.val).subset ?_
    rintro q ⟨hq, eva_108⟩
    exact ⟨⟨q, hq⟩, eva_108, rfl⟩
  · rw [← finsum_subtype_eq_finsum_cond (f := fun q : WittCoordinateLift α × PadicAlgCl p => sum_109 ((H q.1).u q.2 g))
      (fun q : WittCoordinateLift α × PadicAlgCl p => GeneratedFunctionAlgebra (0 : PadicAlgCl p) q.2)]
    exact hd.2

theorem le_one_iff_order_nonneg_of_log_zero_1 {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) : γ ≤ 1 ↔ 0 ≤ sum_109 γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem normalized_orders_eq {F : Type} [Field F] (u u' : Valuation F Γ)
    (hu : ∀ g, eta_100 (u g) = 0) (hu' : ∀ g, eta_100 (u' g) = 0) (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1)
    (π π' : F) (hπ : sum_109 (u π) = 1) (hπ' : sum_109 (u' π') = 1) : ∀ f, sum_109 (u f) = sum_109 (u' f) := by
  have hnz : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → v f ≠ 0 :=
    fun v f hf => (Valuation.ne_zero_iff v).2 hf
  have hmul : ∀ (v : Valuation F Γ) (f g : F), f ≠ 0 → g ≠ 0 →
      sum_109 (v (f * g)) = sum_109 (v f) + sum_109 (v g) := fun v f g hf hg => by
    rw [map_mul]; exact (coordinates_mul_2 (hnz v f hf) (hnz v g hg)).2
  have hinv : ∀ (v : Valuation F Γ) (f : F), sum_109 (v f⁻¹) = -sum_109 (v f) := fun v f => by
    rw [map_inv₀]; exact (lex_coordinates_inv _).2
  have ten_101 : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℕ, sum_109 (v (f ^ n)) = n * sum_109 (v f) := by
    intro v f hf n
    induction n with
    | zero => simp [one_real_and_order_zero.2]
    | succ n ih => rw [pow_succ, hmul v _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring
  have h_loc_4489 : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℤ, sum_109 (v (f ^ n)) = n * sum_109 (v f) := by
    intro v f hf n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, ten_101 v f hf k]
    · rw [zpow_neg, zpow_natCast, hinv, ten_101 v f hf k]; ring
  have hnn : ∀ f, f ≠ 0 → (0 ≤ sum_109 (u f) ↔ 0 ≤ sum_109 (u' f)) := fun f hf => by
    rw [← le_one_iff_order_nonneg_of_log_zero_1 (hnz u f hf) (hu f),
      ← le_one_iff_order_nonneg_of_log_zero_1 (hnz u' f hf) (hu' f)]
    exact h f
  have uniformizer_ne_zero_1 : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; simp [sum_109] at hπ
  have h_ne_zero_1245 : π' ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ'; simp [sum_109] at hπ'
  have hpos : ∀ f, f ≠ 0 → (0 < sum_109 (u f) ↔ 0 < sum_109 (u' f)) := fun f hf => by
    have h1 := hnn f⁻¹ (inv_ne_zero hf)
    rw [hinv, hinv] at h1
    constructor
    · intro hf1
      by_contra hn
      have : 0 ≤ -sum_109 (u' f) := by omega
      have := h1.2 this
      omega
    · intro hf1
      by_contra hn
      have : 0 ≤ -sum_109 (u f) := by omega
      have := h1.1 this
      omega
  have hn1 : 0 < sum_109 (u' π) := (hpos π uniformizer_ne_zero_1).1 (by rw [hπ]; norm_num)
  have h_loc_6540 : 0 < sum_109 (u π') := (hpos π' h_ne_zero_1245).2 (by rw [hπ']; norm_num)
  have bounded_field_representation_one : sum_109 (u' π) = 1 := by
    set n := sum_109 (u' π) with hn
    have hq : π' ^ n / π ≠ 0 := div_ne_zero (zpow_ne_zero _ h_ne_zero_1245) uniformizer_ne_zero_1
    have h_loc_23187 : sum_109 (u' (π' ^ n / π)) = 0 := by
      rw [div_eq_mul_inv, hmul u' _ _ (zpow_ne_zero _ h_ne_zero_1245) (inv_ne_zero uniformizer_ne_zero_1), hinv,
        h_loc_4489 u' π' h_ne_zero_1245, hπ']
      ring
    have has_independent_restrictions := (hnn _ hq).2 (by rw [h_loc_23187])
    have hle : 0 ≤ sum_109 (u (π' ^ n / π)⁻¹) :=
      (hnn _ (inv_ne_zero hq)).2 (by rw [hinv, h_loc_23187]; norm_num)
    rw [hinv] at hle
    have h0 : sum_109 (u (π' ^ n / π)) = 0 := by omega
    rw [div_eq_mul_inv, hmul u _ _ (zpow_ne_zero _ h_ne_zero_1245) (inv_ne_zero uniformizer_ne_zero_1), hinv,
      h_loc_4489 u π' h_ne_zero_1245, hπ] at h0
    have : n * sum_109 (u π') = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h
    · exact h
    · omega
  intro f
  by_cases hf : f = 0
  · subst hf; simp [sum_109]
  set k := sum_109 (u f) with hk
  have hq : f / π ^ k ≠ 0 := div_ne_zero hf (zpow_ne_zero _ uniformizer_ne_zero_1)
  have h0 : sum_109 (u (f / π ^ k)) = 0 := by
    rw [div_eq_mul_inv, hmul u _ _ hf (inv_ne_zero (zpow_ne_zero _ uniformizer_ne_zero_1)), hinv,
      h_loc_4489 u π uniformizer_ne_zero_1, hπ]
    ring
  have has_independent_restrictions := (hnn _ hq).1 (by rw [h0])
  have hle := (hnn _ (inv_ne_zero hq)).1 (by rw [hinv, h0]; norm_num)
  rw [hinv] at hle
  have h_loc_23187 : sum_109 (u' (f / π ^ k)) = 0 := by omega
  rw [div_eq_mul_inv, hmul u' _ _ hf (inv_ne_zero (zpow_ne_zero _ uniformizer_ne_zero_1)), hinv,
    h_loc_4489 u' π uniformizer_ne_zero_1, bounded_field_representation_one] at h_loc_23187
  omega

theorem lt_one_iff_order_pos_1 {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) : γ < 1 ↔ 0 < sum_109 γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem place_lt_one_of_equiv {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u u' : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u)
    (hu' : Place_1 (PadicAlgCl p) u') (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1) {f : F} (hf : u f < 1) :
    u' f < 1 := by
  by_cases h0 : f = 0
  · rw [h0, map_zero]; exact zero_lt_one
  have hn : ∀ v : Valuation F Γ, v f ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 h0
  have hni : ∀ v : Valuation F Γ, v f⁻¹ ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 (inv_ne_zero h0)
  rw [lt_one_iff_order_pos_1 (hn u) (hu.1 f)] at hf
  rw [lt_one_iff_order_pos_1 (hn u') (hu'.1 f)]
  have h1 : ¬ u f⁻¹ ≤ 1 := by
    rw [le_one_iff_order_nonneg_of_log_zero_1 (hni u) (hu.1 _), map_inv₀, (lex_coordinates_inv _).2]
    omega
  rw [h, le_one_iff_order_nonneg_of_log_zero_1 (hni u') (hu'.1 _), map_inv₀, (lex_coordinates_inv _).2] at h1
  omega

theorem residue_scalar_unique {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) {f : F}
    {c₁ c₂ : PadicAlgCl p} (h₁ : u (f - algebraMap (PadicAlgCl p) F c₁) < 1)
    (h₂ : u (f - algebraMap (PadicAlgCl p) F c₂) < 1) : c₁ = c₂ := by
  by_contra eva_108
  have hc := padic_place_constant_eq_one_2 hu (sub_ne_zero.2 (Ne.symm eva_108))
  have he : algebraMap (PadicAlgCl p) F (c₂ - c₁) =
      (f - algebraMap (PadicAlgCl p) F c₁) + -(f - algebraMap (PadicAlgCl p) F c₂) := by
    rw [map_sub]; ring
  have hlt : u (algebraMap (PadicAlgCl p) F (c₂ - c₁)) < 1 := by
    rw [he]
    exact Valuation.map_add_lt _ h₁ (by rw [Valuation.map_neg]; exact h₂)
  rw [hc] at hlt
  exact lt_irrefl _ hlt

theorem residue_perturbation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) {y : F}
    (hy : y ≠ 0) {c t : PadicAlgCl p} (hc : ‖c‖ ≤ 1) (ht : ‖t‖ < 1)
    (h₁ : u (y - algebraMap (PadicAlgCl p) F c) < 1)
    (h₂ : u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1) : False := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [map_zero, sub_zero] at h₁
    have hyi : u y⁻¹ ≤ 1 := by
      have he : y⁻¹ = (y⁻¹ - algebraMap (PadicAlgCl p) F t) + algebraMap (PadicAlgCl p) F t := by
        ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans (max_le h₂.le ?_)
      by_cases exc_101 : t = 0
      · rw [exc_101, map_zero, map_zero]; exact zero_le'
      · rw [padic_place_constant_eq_one_2 hu exc_101]
    have hn : u y ≠ 0 := (Valuation.ne_zero_iff u).2 hy
    rw [lt_one_iff_order_pos_1 hn (hu.1 y)] at h₁
    rw [le_one_iff_order_nonneg_of_log_zero_1 ((Valuation.ne_zero_iff u).2 (inv_ne_zero hy)) (hu.1 _),
      map_inv₀, (lex_coordinates_inv _).2] at hyi
    omega
  · have hcu := padic_place_constant_eq_one_2 hu hc0
    have hι : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have h_loc_99 : u y = 1 := by
      have he : y = algebraMap (PadicAlgCl p) F c + (y - algebraMap (PadicAlgCl p) F c) := by ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hcu]; exact h₁), hcu]
    have h₃ : u (y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹) < 1 := by
      have he : y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹ =
          -(y - algebraMap (PadicAlgCl p) F c) * (y⁻¹ * (algebraMap (PadicAlgCl p) F c)⁻¹) := by
        rw [map_inv₀]; field_simp; ring
      rw [he, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, h_loc_99, hcu]
      simpa using h₁
    have htc := residue_scalar_unique hu h₂ h₃
    have : ‖t‖ * ‖c‖ = 1 := by rw [htc, ← norm_mul, inv_mul_cancel₀ hc0, norm_one]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [norm_nonneg c]

theorem generated_function_algebra_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z : F} (H : AnalyticLocalSection l D z (0 : PadicAlgCl p))
    (a : PadicAlgCl p) (ha : GeneratedFunctionAlgebra (0 : PadicAlgCl p) a) :
    H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨mat_106, hz⟩ := H.place a ha
  exact lt_one_of_order_pos_4 (mat_106.1 _) (by rw [hz]; norm_num)

theorem differential_quotient_section {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {α : PadicAlgCl p} {x y : F} (q : Quotient (differential_family_estimate α))
    (H : AnalyticLocalSection l D (local_parameter x y (some q : WittCoordinateLift α)) (0 : PadicAlgCl p))
    (hH : H.toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y (some q : WittCoordinateLift α))) (a : PadicAlgCl p)
    (ha : GeneratedFunctionAlgebra (0 : PadicAlgCl p) a) :
    ∃ complex_of_rooted_direction_system exists_residue_unit_generator : PadicAlgCl p, ‖complex_of_rooted_direction_system - (rep q).1‖ < 1 ∧ ‖exists_residue_unit_generator - (rep q).2‖ < 1 ∧
      H.u a (x - algebraMap (PadicAlgCl p) F complex_of_rooted_direction_system) < 1 ∧
      H.u a (y - algebraMap (PadicAlgCl p) F exists_residue_unit_generator) < 1 := by
  have coordinate_height_bound_one := generated_function_algebra_estimate H a ha
  obtain ⟨t, ht, hη⟩ := hH.value a ha
  simp only [local_parameter] at coordinate_height_bound_one
  simp only [lift_coordinate_factor] at hη
  split_ifs at coordinate_height_bound_one hη with hk
  · refine ⟨(rep q).1 + a, (rep q).2 + t, by simpa using ha.1, by simpa using ht, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact coordinate_height_bound_one
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
  · refine ⟨(rep q).1 + t, (rep q).2 + a, by simpa using ht, by simpa using ha.1, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact coordinate_height_bound_one

theorem tate_nonzero_y_sections (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i)) :
    ∀ (i j : WittCoordinateLift α) (a b : PadicAlgCl p), GeneratedFunctionAlgebra (0 : PadicAlgCl p) a →
      GeneratedFunctionAlgebra (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b := by
  intro i j a b ha hb h
  have hpi := ((H i).place a ha).1
  have hpj := ((H j).place b hb).1
  have hb1 : ∀ (q : Quotient (differential_family_estimate α)) (c : PadicAlgCl p), ‖c - (rep q).2‖ < 1 → ‖c‖ ≤ 1 := by
    intro q c hc
    have := IsUltrametricDist.norm_add_le_max (c - (rep q).2) (rep q).2
    rw [sub_add_cancel] at this
    exact this.trans (max_le hc.le q.out.2.2.2)
  have hij : i = j := by
    rcases i with _ | q <;> rcases j with _ | q'
    · rfl
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value a ha
      obtain ⟨complex_of_rooted_direction_system, exists_residue_unit_generator, -, h_mem_2362, -, h1⟩ := differential_quotient_section q' (H (some q')) (hH (some q')) b hb
      have h_loc_21736 := place_lt_one_of_equiv hpj hpi (fun f => (h f).symm) h1
      exact residue_perturbation_bound hpi hy (hb1 q' exists_residue_unit_generator h_mem_2362) ht h_loc_21736 h2
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value b hb
      obtain ⟨complex_of_rooted_direction_system, exists_residue_unit_generator, -, h_mem_2362, -, h1⟩ := differential_quotient_section q (H (some q)) (hH (some q)) a ha
      have h_loc_21736 := place_lt_one_of_equiv hpi hpj h h1
      exact residue_perturbation_bound hpj hy (hb1 q exists_residue_unit_generator h_mem_2362) ht h_loc_21736 h2
    · congr 1
      obtain ⟨complex_of_rooted_direction_system, exists_residue_unit_generator, hx, hy1, h1, h2⟩ := differential_quotient_section q (H (some q)) (hH (some q)) a ha
      obtain ⟨h_loc_3463, h_arg_6340, hx', h_loc_9324, h_loc_21736, h2'⟩ :=
        differential_quotient_section q' (H (some q')) (hH (some q')) b hb
      have e1 := residue_scalar_unique hpi h1
        (place_lt_one_of_equiv hpj hpi (fun f => (h f).symm) h_loc_21736)
      have e2 := residue_scalar_unique hpi h2
        (place_lt_one_of_equiv hpj hpi (fun f => (h f).symm) h2')
      subst e1 e2
      apply Quotient.out_equiv_out.1
      exact ⟨norm_sub_lt_one_trans (by rw [norm_sub_rev]; exact hx) hx',
        norm_sub_lt_one_trans (by rw [norm_sub_rev]; exact hy1) h_loc_9324⟩
  subst hij
  refine ⟨rfl, ?_⟩
  have h1 := generated_function_algebra_estimate (H i) a ha
  have h2 := generated_function_algebra_estimate (H i) b hb
  exact residue_scalar_unique hpi h1 (place_lt_one_of_equiv hpj hpi (fun f => (h f).symm) h2)

theorem tate_nonzero_y_local_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i))
    (w : WittCoordinateLift α → Valuation F Γ) (hw : ∀ i : WittCoordinateLift α, (H i).Germ true (w i))
    (szp_100 : ∀ u : Valuation F Γ, Place_1 (PadicAlgCl p) u → (∃ g, sum_109 (u g) ≠ 0) →
      ∃ (i : WittCoordinateLift α) (a : PadicAlgCl p), GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (exists_weighted_homogeneous_monic_relation : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, Place_1 (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, sum_109 (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, Place_1 (PadicAlgCl p) v → (∃ f, sum_109 (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | sum_109 (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, sum_109 (u t g) = 0) :
    ∀ g, {i | sum_109 (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, sum_109 (w i g) = 0 :=
  local_parameter_family_bound p F D l α x y H w hw
    (local_parameter_family_comparison p F D l α x y H (tate_nonzero_y_sections p F D l α x y hy H hH) szp_100 exists_weighted_homogeneous_monic_relation)

theorem value_eq_one_of_coordinates_zero {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem place_nonzero_constant_eq_one_1 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  value_eq_one_of_coordinates_zero ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem place_algebra_map_le_one_3 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_nonzero_constant_eq_one_1 hu hc).le

theorem valuation_polynomial_eq_one {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine place_nonzero_constant_eq_one_1 hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have height_ratio_le := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at height_ratio_le; exact hP height_ratio_le.symm
    have exists_weighted_homogeneous_monic_relation : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← height_ratio_le, map_mul, map_mul, ih _ exists_weighted_homogeneous_monic_relation hQ]
    simp [hx]

theorem place_le_one_on_adjoin {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, valuation_polynomial_eq_one   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (valuation_polynomial_eq_one        hu hx _ r rfl hr).le

theorem lt_mul_of_one_lt_left_1 {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem valuation_le_one_of_finite {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have eva_108 : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) eva_108 (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (place_le_one_on_adjoin hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact lt_mul_of_one_lt_left_1 (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem order_zero_of_finite_extension {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : sum_109 (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, sum_109]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := valuation_le_one_of_finite hu           hx hfin g
    have hle' := valuation_le_one_of_finite             hu hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra eva_108
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle eva_108) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [sum_109]
    rfl

theorem lt_one_of_mul_lt_right_1 {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem lt_one_or_lt_one_of_mul_lt_one {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem exists_tate_fiber_roots {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem tate_place_extension (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : valuation_extension_condition_12 p l) (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivation D)
    (hE : ∀ i : WittCoordinateLift α, IsIntegralPlanePresentation (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) (witt_lift_equation i))
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i))
    (hP : ∀ i : WittCoordinateLift α, respects_degree_bound (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i)) :
    ∀ u : Valuation F Γ, Place_1 (PadicAlgCl p) u → (∃ g, sum_109 (u g) ≠ 0) →
      ∃ (i : WittCoordinateLift α) (a : PadicAlgCl p), GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : WittCoordinateLift α) (a : PadicAlgCl p), GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := place_algebra_map_le_one_3 hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra eva_108
      push Not at eva_108
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (place_algebra_map_le_one_3 hu a)))
          (eva_108 a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(tate_coordinates_transcendental p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (order_zero_of_finite_extension hu hx' hfin g)
    have coefficient_linear_map_3 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' coefficient_linear_map_3))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (lt_mul_of_one_lt_left_1 hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨evr_100, blm_100, hb1, hb2, hsum, h_loc_11134⟩ := exists_tate_fiber_roots α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) h_loc_11134
    simp only [map_mul, map_neg, map_pow] at hP
    have height_bound_prod : (y - algebraMap (PadicAlgCl p) F evr_100) * (y - algebraMap (PadicAlgCl p) F blm_100) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have h_mem_588 : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (place_algebra_map_le_one_3 hu a)
        · rw [← map_pow]; exact place_algebra_map_le_one_3 hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F evr_100) *
        (y - algebraMap (PadicAlgCl p) F blm_100)) < 1 := by
      rw [height_bound_prod, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_mem_588) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (place_algebra_map_le_one_3 hu b))
    obtain ⟨b, hb, h_ne_zero_121⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases lt_one_or_lt_one_of_mul_lt_one (hyb evr_100) (hyb blm_100) hlt with h | h
      · exact ⟨evr_100, hb1, h⟩
      · exact ⟨blm_100, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : padic_point_fiber α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (differential_family_estimate α) := Quotient.mk (differential_family_estimate α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := differential_family_estimate α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have specialize_coefficients : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [local_parameter, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [lift_coordinate_factor, hs, ↓reduceIte]
          rw [specialize_coefficients]; exact h_ne_zero_121
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [local_parameter, hs, ↓reduceIte]
          rw [specialize_coefficients]; exact h_ne_zero_121
        · simp only [lift_coordinate_factor, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with harnack_imaginary_part | harnack_imaginary_part
        · exact hab ⟨harnack_imaginary_part, hc.trans (max_le harnack_imaginary_part le_rfl)⟩
        · rw [max_eq_left harnack_imaginary_part.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos harnack_imaginary_part) 2) (sub_pos.2 harnack_imaginary_part)]
      have h_loc_12395 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h_loc_12395; exact absurd h_loc_12395 (not_lt.2 zero_le_one)
      have valuation_polynomial_data : u (algebraMap (PadicAlgCl p) F b) = 1 := place_nonzero_constant_eq_one_1 hu analytic_polynomial_condition_of_special_linear
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).2 analytic_polynomial_condition_of_special_linear
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [valuation_polynomial_data]; exact h_ne_zero_121), valuation_polynomial_data]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one h_loc_12395)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h_loc_12395
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, valuation_polynomial_data, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, valuation_polynomial_data, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_algebra_map_le_one_3 hu a)) h_ne_zero_121
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, valuation_polynomial_data, one_mul, div_one, Valuation.map_sub_swap]
        exact h_ne_zero_121
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have coefficient_linear_map_3 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' coefficient_linear_map_3 hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (lt_mul_of_one_lt_left_1 hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_right_1 (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_right_1 (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

namespace padic_derivation_estimate

theorem transcendental_of_not_mem_range_1 {K F : Type} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (g : F) (hg : g ∉ Set.range (algebraMap K F)) : Transcendental K g := by
  intro halg
  have exists_weighted_homogeneous_monic_relation := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral)
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one K g exists_weighted_homogeneous_monic_relation)
  exact hg ⟨c, hc⟩

theorem trdeg_eq_one_of_algebraic_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) :
    Algebra.trdeg K F = 1 := by
  have hind : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.2 hx
  have hb : IsTranscendenceBasis K (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]

theorem algebraic_over_transcendental_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) (g : F)
    (hg : Transcendental K g) : Algebra.IsAlgebraic K⟮g⟯ F := by
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.2 hg
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [trdeg_eq_one_of_algebraic_adjoin x hx halg, Cardinal.mk_fintype, Fintype.card_unit,
        Nat.cast_one])
  have := hb.isAlgebraic_field
  rwa [Set.range_const] at this

theorem finite_over_nonconstant_adjoin {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (g : F)
    (hg : g ∉ Set.range (algebraMap K F)) :
    Transcendental K g ∧ FiniteDimensional K⟮g⟯ F := by
  have hgt := transcendental_of_not_mem_range_1 g hg
  refine ⟨hgt, ?_⟩
  have halg : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite K⟮x⟯ F
  have h_loc_1699 := algebraic_over_transcendental_adjoin x hx halg g hgt
  let M : IntermediateField K⟮g⟯ F := IntermediateField.adjoin K⟮g⟯ {x}
  have h_le_7173 : FiniteDimensional K⟮g⟯ M :=
    IntermediateField.adjoin.finiteDimensional (h_loc_1699.isAlgebraic x).isIntegral
  have hle : K⟮x⟯ ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self K⟮g⟯ x
  letI : Algebra K⟮x⟯ M := ((IntermediateField.inclusion hle).toRingHom : K⟮x⟯ →+* M).toAlgebra
  haveI : IsScalarTower K⟮x⟯ M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite K⟮x⟯ M F
  exact Module.Finite.trans M F

theorem exists_ratfunc_hom_of_transcendental {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (hz : Transcendental K z)
    (hfin : FiniteDimensional K⟮z⟯ F) :
    ∃ φ : RatFunc K →+* F, φ RatFunc.X = z ∧ (∀ c : K, φ (algebraMap K (RatFunc K) c) = algebraMap K F c) ∧
      letI := φ.toAlgebra
      FiniteDimensional (RatFunc K) F ∧ finrank (RatFunc K) F = finrank K⟮z⟯ F := by
  let e := RatFunc.algEquivOfTranscendental z hz
  let φ : RatFunc K →+* F := (algebraMap K⟮z⟯ F).comp e.toRingEquiv.toRingHom
  refine ⟨φ, ?_, ?_, ?_⟩
  · show ((e RatFunc.X : K⟮z⟯) : F) = z
    exact RatFunc.algEquivOfTranscendental_X z hz
  · intro c
    show ((e (algebraMap K (RatFunc K) c) : K⟮z⟯) : F) = algebraMap K F c
    rw [e.commutes]
    rfl
  · letI := φ.toAlgebra
    have hr : finrank (RatFunc K) F = finrank K⟮z⟯ F :=
      Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
    exact ⟨Module.finite_of_finrank_pos (hr ▸ Module.finrank_pos), hr⟩

theorem prime_over_variable_property {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K[X] F] [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F]
    [FunctionField K F] (P : Ideal (FunctionField.ringOfIntegers K F))
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])})
      (FunctionField.ringOfIntegers K F)) :
    (Ideal.span {(X : K[X])}).inertiaDeg' P = 1 := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  haveI : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective K F)
  obtain ⟨hPp, hPl⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
  haveI := hPp
  haveI := hPl
  have h_loc_542 : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(X : K[X])})
  rw [Ideal.inertiaDeg'_algebraMap]
  letI := Ideal.Quotient.field (Ideal.span {(X : K[X])})
  letI := Ideal.Quotient.field P
  have e : (K[X] ⧸ Ideal.span {(X : K[X])}) ≃+* K :=
    (Ideal.quotEquivOfEq (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : K)).toRingEquiv
  haveI : IsAlgClosed (K[X] ⧸ Ideal.span {(X : K[X])}) := IsAlgClosed.of_ringEquiv K _ e.symm
  exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem sum_over_primes_above_variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [FunctionField K F] :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])}) (FunctionField.ringOfIntegers K F),
      (Ideal.span {(X : K[X])}).ramificationIdx' P = finrank (RatFunc K) F := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  haveI : Module.Finite K[X] (FunctionField.ringOfIntegers K F) :=
    IsIntegralClosure.finite K[X] (RatFunc K) F _
  rw [← Ideal.sum_ramification_inertia (FunctionField.ringOfIntegers K F) (RatFunc K) F hp0]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [prime_over_variable_property P hP, mul_one]

def order_coordinate_hom : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex ((0 : ℝ), k)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((0 : ℝ), a + b) = toLex ((0 : ℝ) + 0, a + b)
    rw [add_zero]

def discrete_value_monoid_with_zero_hom_1 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative order_coordinate_hom)

theorem map_exp_lex (k : ℤ) :
    discrete_value_monoid_with_zero_hom_1 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem value_embedding_le_iff (a b : WithZero (Multiplicative ℤ)) :
    discrete_value_monoid_with_zero_hom_1 a ≤ discrete_value_monoid_with_zero_hom_1 b ↔ a ≤ b := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [discrete_value_monoid_with_zero_hom_1]
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => simp [discrete_value_monoid_with_zero_hom_1]
    | coe n =>
      have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
      have hn : (n : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd n) := rfl
      rw [hm, hn, map_exp_lex, map_exp_lex, WithZero.exp_le_exp,
        WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      simp

theorem order_of_embedded_exponent (k : ℤ) : sum_109 (discrete_value_monoid_with_zero_hom_1 (WithZero.exp k)) = -k := by
  simp [sum_109, map_exp_lex]

theorem log_discrete_value_eq_zero (γ : WithZero (Multiplicative ℤ)) :
    eta_100 (discrete_value_monoid_with_zero_hom_1 γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [eta_100, discrete_value_monoid_with_zero_hom_1]
  | coe m =>
    have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
    rw [hm]
    simp [eta_100, map_exp_lex]

theorem prime_place_of_function_field {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F)) :
    ∃ v : Valuation F Γ, Place_1 K v ∧ (∃ f, sum_109 (v f) = 1) ∧
      (∀ r : FunctionField.ringOfIntegers K F, v r ≤ 1) ∧ (∀ r : FunctionField.ringOfIntegers K F, v r < 1 ↔ r ∈ P.asIdeal) ∧
      sum_109 (v (algebraMap K[X] F X)) = (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal := by
  classical
  have hmono : Monotone discrete_value_monoid_with_zero_hom_1 :=
    fun a b h => (value_embedding_le_iff a b).2 h
  refine ⟨(P.valuation F).map discrete_value_monoid_with_zero_hom_1 hmono, ⟨fun g => ?_, fun c => ?_⟩, ?_,
    fun r => ?_, fun r => ?_, ?_⟩
  · rw [Valuation.map_apply]
    exact log_discrete_value_eq_zero _
  · by_cases hc : c = 0
    · simp [hc, sum_109]
    · have hR : algebraMap K F c = algebraMap (FunctionField.ringOfIntegers K F) F
          (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
          IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
          RatFunc.algebraMap_eq_C]
      have hu : IsUnit (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) :=
        (Polynomial.isUnit_C.2 (Ne.isUnit hc)).map _
      have hnot : algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c) ∉
          P.asIdeal := fun h => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
      rw [hR, Valuation.map_apply, (P.valuation_eq_one_iff_notMem (K := F)).2 hnot]
      show sum_109 (discrete_value_monoid_with_zero_hom_1 (WithZero.exp 0)) = 0
      rw [order_of_embedded_exponent, neg_zero]
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
    exact ⟨π, by rw [Valuation.map_apply, hπ, order_of_embedded_exponent, neg_neg]⟩
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, Valuation.map_apply, ← map_one discrete_value_monoid_with_zero_hom_1]
    exact hmono (P.valuation_le_one (K := F) r)
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, Valuation.map_apply, ← map_one discrete_value_monoid_with_zero_hom_1, ← not_le,
      value_embedding_le_iff, not_le]
    exact P.valuation_lt_one_iff_mem (K := F) r
  · have hX : algebraMap K[X] F X = algebraMap (FunctionField.ringOfIntegers K F) F
        (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) :=
      IsScalarTower.algebraMap_apply _ _ _ _
    have hr0 : algebraMap K[X] (FunctionField.ringOfIntegers K F) X ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective K F)]
      exact Polynomial.X_ne_zero
    obtain ⟨n, wed_100⟩ : ∃ n : ℕ,
        P.intValuation (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) =
          WithZero.exp (-(n : ℤ)) := ⟨_, P.intValuation_if_neg hr0⟩
    rw [hX, Valuation.map_apply, P.valuation_of_algebraMap, wed_100, order_of_embedded_exponent, neg_neg]
    have he : (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal = n := by
      apply Ideal.ramificationIdx'_spec
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, wed_100]
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, wed_100, WithZero.exp_le_exp]
        push_cast
        omega
    rw [he]

theorem function_field_valuation_condition {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : Place_1 K u) (eva_108 : ∃ f, sum_109 (u f) ≠ 0)
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F))
    (hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) (h_loc_14659 : ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal) :
    ∀ f, u f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal ∧ f = a / b := by
  intro f
  have hunit : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → u b = 1 := fun b hb =>
    le_antisymm (hR b) (not_lt.mp fun h => hb ((h_loc_14659 b).mp h))
  have h_ne_zero_207 : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → (b : F) ≠ 0 := by
    intro b hb h0
    apply hb
    have analytic_polynomial_condition_of_special_linear : b = 0 := by exact_mod_cast h0
    rw [analytic_polynomial_condition_of_special_linear]
    exact P.asIdeal.zero_mem
  have e : ∀ r : FunctionField.ringOfIntegers K F,
      algebraMap (FunctionField.ringOfIntegers K F) F r = (r : F) := fun r => rfl
  constructor
  · intro hf
    obtain ⟨n, d, hnd | hnd⟩ :=
      IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (K := F) P f
    · rw [e, e] at hnd
      exact ⟨n, d, d.2, eq_div_of_mul_eq (h_ne_zero_207 _ d.2) hnd⟩
    · rw [e, e] at hnd
      by_cases hn : n ∈ P.asIdeal
      · exfalso
        have h1 := congrArg u hnd
        rw [map_mul, hunit _ d.2] at h1
        have h2 : u f * u n < 1 :=
          calc u f * u n ≤ 1 * u n := by gcongr
            _ = u n := one_mul _
            _ < 1 := (h_loc_14659 n).mpr hn
        rw [h1] at h2
        exact lt_irrefl _ h2
      · exact ⟨d, n, hn, eq_div_of_mul_eq (h_ne_zero_207 _ hn) hnd⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [map_div₀, hunit b hb, div_one]
    exact hR a

theorem place_bound_on_polynomials {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    (u : Valuation F Γ) (hu : Place_1 K u) (hX : u (algebraMap K[X] F X) ≤ 1) (q : K[X]) :
    u (algebraMap K[X] F q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a =>
    have e : algebraMap K[X] F (Polynomial.C a) = algebraMap K F a := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
        IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
        RatFunc.algebraMap_eq_C]
    rw [e]; exact place_algebra_map_le_one_3 hu a
  | add p q hp hq => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]; exact mul_le_one' h hX

theorem place_le_one_of_integral {K F : Type} [Field K] [Field F] [Algebra K[X] F]
    (u : Valuation F Γ) (mem_adjoint_orbit_approximation_1 : ∀ q : K[X], u (algebraMap K[X] F q) ≤ 1) (f : F)
    (hf : IsIntegral K[X] f) : u f ≤ 1 := by
  by_contra hf1
  push Not at hf1
  obtain ⟨p, hm, h0⟩ := hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul] at h0
  have eq_zero_of_rat_mul_integral : u f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf1)
  have eva_108 : u (f ^ p.natDegree) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ eq_zero_of_rat_mul_integral
  have hlt := Valuation.map_sum_lt u (s := Finset.range p.natDegree)
    (f := fun i => algebraMap K[X] F (p.coeff i) * f ^ i) eva_108 (by
      intro i hi
      rw [map_mul, map_pow, map_pow]
      calc u (algebraMap K[X] F (p.coeff i)) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (mem_adjoint_orbit_approximation_1 _)
        _ < u f ^ p.natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact lt_mul_of_one_lt_left_1 (one_lt_pow' hf1 k.succ_ne_zero)
            (pow_ne_zero _ eq_zero_of_rat_mul_integral))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt


theorem function_field_place_restriction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : Place_1 K u) (eva_108 : ∃ f, sum_109 (u f) ≠ 0)
    (hX : u (algebraMap K[X] F X) ≤ 1) :
    (∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F), ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal := by
  have mem_adjoint_orbit_approximation_1 := place_bound_on_polynomials u hu hX
  have hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1 :=
    fun r => place_le_one_of_integral u mem_adjoint_orbit_approximation_1 r r.2
  refine ⟨hR, ?_⟩
  obtain ⟨g, hg0, hg⟩ : ∃ g : F, g ≠ 0 ∧ u g < 1 := by
    obtain ⟨f, hf⟩ := eva_108
    have eq_zero_of_rat_mul_integral : f ≠ 0 := by rintro rfl; simp [sum_109] at hf
    have hf1 : u f ≠ 1 := by intro h; rw [h] at hf; exact hf one_real_and_order_zero.2
    rcases lt_or_gt_of_ne hf1 with h | h
    · exact ⟨f, eq_zero_of_rat_mul_integral, h⟩
    · refine ⟨f⁻¹, inv_ne_zero eq_zero_of_rat_mul_integral, ?_⟩
      apply lt_one_of_mul_lt_right_1 (b := u f)
      rw [← map_mul, inv_mul_cancel₀ eq_zero_of_rat_mul_integral, map_one, one_mul]
      exact h
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (FunctionField.ringOfIntegers K F)) g
  have analytic_polynomial_condition_of_special_linear : (b : FunctionField.ringOfIntegers K F) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hbF : ((b : FunctionField.ringOfIntegers K F) : F) ≠ 0 := by
    intro h; apply analytic_polynomial_condition_of_special_linear; exact Subtype.ext h
  have hab' : g * ((b : FunctionField.ringOfIntegers K F) : F) = (a : F) := hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hg0
    have : g * ((b : FunctionField.ringOfIntegers K F) : F) = 0 := by rw [hab']; rfl
    exact (mul_eq_zero.1 this).resolve_right hbF
  have ha : u (a : F) < 1 := by
    rw [← hab', map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR _)) hg
  let P : Ideal (FunctionField.ringOfIntegers K F) :=
    { carrier := {r | u (r : F) < 1}
      add_mem' := fun {x y} hx hy => by
        show u ((x : F) + (y : F)) < 1
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := by show u ((0 : FunctionField.ringOfIntegers K F) : F) < 1; simp
      smul_mem' := fun c x hx => by
        show u ((c : F) * (x : F)) < 1
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hR c)) hx }
  have h_le_7967 : P.IsPrime :=
    { ne_top' := by
        rw [Ideal.ne_top_iff_one]
        show ¬ u ((1 : FunctionField.ringOfIntegers K F) : F) < 1
        simp
      mem_or_mem' := fun {x y} hxy => by
        have h : u (x : F) * u (y : F) < 1 := by
          rw [← map_mul]; exact hxy
        exact lt_one_or_lt_one_of_mul_lt_one (hR x) (hR y) h }
  have hPb : P ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨a, ha, ha0⟩
  exact ⟨⟨P, h_le_7967, hPb⟩, fun r => Iff.rfl⟩

theorem place_lt_one_iff {F : Type} [Field F] (u v : Valuation F Γ)
    (hu : ∀ g, eta_100 (u g) = 0) (wed_100 : ∀ g, eta_100 (v g) = 0) (h : ∀ f, u f ≤ 1 ↔ v f ≤ 1)
    (π π' : F) (hπ : sum_109 (u π) = 1) (hπ' : sum_109 (v π') = 1) (f : F) : u f < 1 ↔ v f < 1 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [lt_one_iff_order_pos_1 ((Valuation.ne_zero_iff u).2 hf) (hu f),
    lt_one_iff_order_pos_1 ((Valuation.ne_zero_iff v).2 hf) (wed_100 f),
    normalized_orders_eq u v hu wed_100 h π π' hπ hπ' f]

theorem function_field_place_family {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (T : Type) (u : T → Valuation F Γ) (hP : ∀ t, Place_1 K (u t))
    (h1 : ∀ t, ∃ f, sum_109 (u t f) = 1) (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, Place_1 K v → (∃ f, sum_109 (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    {t | u t (algebraMap K[X] F X) < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t (algebraMap K[X] F X) < 1), sum_109 (u t (algebraMap K[X] F X)) =
        (finrank (RatFunc K) F : ℤ) := by
  classical
  set prepend_coordinate_pair : F := algebraMap K[X] F X with h_loc_16121
  set I : Ideal K[X] := Ideal.span {(X : K[X])} with hI
  have hIm : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have h_le_1237 : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have h_ne_zero_202 : prepend_coordinate_pair ≠ 0 := by
    rw [h_loc_16121, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]
    exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero_iff _
      (IsFractionRing.injective K[X] (RatFunc K))).2 Polynomial.X_ne_zero)
  have h_inj_32 : Function.Injective (algebraMap K[X] F) := by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) F, RingHom.coe_comp]
    exact (algebraMap (RatFunc K) F).injective.comp (IsFractionRing.injective K[X] (RatFunc K))
  haveI : FaithfulSMul K[X] F := (faithfulSMul_iff_algebraMap_injective K[X] F).2 h_inj_32
  haveI : Module.IsTorsionFree K[X] F := inferInstance
  haveI : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Subalgebra.instIsTorsionFree _
  have eva_108 : ∀ t, ∃ f, sum_109 (u t f) ≠ 0 := fun t => by
    obtain ⟨f, hf⟩ := h1 t; exact ⟨f, by rw [hf]; exact one_ne_zero⟩
  have hF : ∀ t, u t prepend_coordinate_pair < 1 → (∀ r : FunctionField.ringOfIntegers K F, u t r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F),
        ∀ r : FunctionField.ringOfIntegers K F, u t r < 1 ↔ r ∈ P.asIdeal :=
    fun t ht => function_field_place_restriction (u t) (hP t) (eva_108 t) ht.le
  choose P h_loc_11712 using fun t (ht : u t prepend_coordinate_pair < 1) => (hF t ht).2
  let distribution_condition : FunctionField.ringOfIntegers K F := algebraMap K[X] _ X
  have hXR : ((distribution_condition : FunctionField.ringOfIntegers K F) : F) = prepend_coordinate_pair := rfl
  have h_loc_4314 : ∀ t (ht : u t prepend_coordinate_pair < 1), distribution_condition ∈ (P t ht).asIdeal := fun t ht =>
    (h_loc_11712 t ht distribution_condition).1 (by rw [hXR]; exact ht)
  have hmem : ∀ t (ht : u t prepend_coordinate_pair < 1),
      (P t ht).asIdeal ∈
        IsDedekindDomain.primesOverFinset I (FunctionField.ringOfIntegers K F) := by
    intro t ht
    rw [IsDedekindDomain.mem_primesOverFinset_iff h_le_1237]
    refine ⟨(P t ht).isPrime, ⟨?_⟩⟩
    refine hIm.eq_of_le ((P t ht).isPrime.comap _).ne_top ?_
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact h_loc_4314 t ht
  have h_loc_16034 : ∀ t (ht : u t prepend_coordinate_pair < 1) f, u t f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F,
      b ∉ (P t ht).asIdeal ∧ f = a / b := fun t ht =>
    function_field_valuation_condition (u t) (hP t) (eva_108 t) (P t ht) (hF t ht).1 (h_loc_11712 t ht)
  have finite_criterion_of_specialization : ∀ t (ht : u t prepend_coordinate_pair < 1),
      sum_109 (u t prepend_coordinate_pair) = (I.ramificationIdx' (P t ht).asIdeal : ℤ) := by
    intro t ht
    obtain ⟨v, coordinate_pair_polynomial_1, ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩, h_mem_2323, h_loc_18550, h_arg_12349⟩ := prime_place_of_function_field (K := K) (F := F) (P t ht)
    have h_loc_23405 := function_field_valuation_condition v coordinate_pair_polynomial_1 ⟨pair_eq_code_of_equality, by rw [eq_zero_of_rat_mul_integral]; exact one_ne_zero⟩ (P t ht) h_mem_2323 h_loc_18550
    have h_loc_19963 : ∀ f, u t f ≤ 1 ↔ v f ≤ 1 := fun f => by rw [h_loc_16034 t ht f, h_loc_23405 f]
    obtain ⟨π, hπ⟩ := h1 t
    rw [normalized_orders_eq (u t) v (hP t).1 coordinate_pair_polynomial_1.1 h_loc_19963 π pair_eq_code_of_equality hπ eq_zero_of_rat_mul_integral prepend_coordinate_pair, h_arg_12349]
  let g : T → Ideal (FunctionField.ringOfIntegers K F) :=
    fun t => if ht : u t prepend_coordinate_pair < 1 then (P t ht).asIdeal else ⊥
  have hg : ∀ t (ht : u t prepend_coordinate_pair < 1), g t = (P t ht).asIdeal := fun t ht => by
    simp only [g, dif_pos ht]
  have hinj : ∀ t (ht : u t prepend_coordinate_pair < 1) t' (ht' : u t' prepend_coordinate_pair < 1), g t = g t' → t = t' := by
    intro t ht t' ht' he
    rw [hg t ht, hg t' ht'] at he
    apply hd
    intro f
    rw [h_loc_16034 t ht f, h_loc_16034 t' ht' f, he]
  have hfin : {t | u t prepend_coordinate_pair < 1}.Finite := by
    refine Set.Finite.of_finite_image (f := g) ((IsDedekindDomain.primesOverFinset I
      (FunctionField.ringOfIntegers K F)).finite_toSet.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, hg t ht]; exact hmem t ht
    · intro t ht t' ht' he; exact hinj t ht t' ht' he
  refine ⟨hfin, ?_⟩
  have hC := congrArg (Nat.cast : ℕ → ℤ) (sum_over_primes_above_variable (K := K) (F := F))
  push_cast at hC
  rw [← hC]
  change ∑ᶠ t ∈ {t | u t prepend_coordinate_pair < 1}, sum_109 (u t prepend_coordinate_pair) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_bij (fun t _ => g t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : u t prepend_coordinate_pair < 1 := hfin.mem_toFinset.1 ht
    rw [hg t ht']; exact hmem t ht'
  · intro t ht t' ht' he
    exact hinj t (hfin.mem_toFinset.1 ht) t' (hfin.mem_toFinset.1 ht') he
  · intro Q hQ
    have h_loc_1754 := (IsDedekindDomain.mem_primesOverFinset_iff h_le_1237 _).1 hQ
    haveI hQp : Q.IsPrime := h_loc_1754.1
    have hQl : I = Q.under K[X] := h_loc_1754.2.1
    have h_le_503 : distribution_condition ∈ Q := by
      have : (X : K[X]) ∈ Q.under K[X] := by
        rw [← hQl, hI]; exact Ideal.subset_span rfl
      exact this
    have hQb : Q ≠ ⊥ := by
      intro h0; rw [h0, Ideal.mem_bot] at h_le_503
      apply h_ne_zero_202; rw [← hXR, h_le_503]; rfl
    let Q' : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F) := ⟨Q, hQp, hQb⟩
    obtain ⟨v, coordinate_pair_polynomial_1, ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩, h_mem_2323, h_loc_18550, -⟩ := prime_place_of_function_field (K := K) (F := F) Q'
    obtain ⟨t, ht⟩ := hc v coordinate_pair_polynomial_1 ⟨pair_eq_code_of_equality, by rw [eq_zero_of_rat_mul_integral]; exact one_ne_zero⟩
    obtain ⟨π, hπ⟩ := h1 t
    have hlt := place_lt_one_iff v (u t) coordinate_pair_polynomial_1.1 (hP t).1 ht pair_eq_code_of_equality π eq_zero_of_rat_mul_integral hπ
    have htX : u t prepend_coordinate_pair < 1 := by rw [← hlt, ← hXR]; exact (h_loc_18550 distribution_condition).2 h_le_503
    refine ⟨t, hfin.mem_toFinset.2 htX, ?_⟩
    show g t = Q
    rw [hg t htX]
    ext r
    rw [← h_loc_11712 t htX r, ← hlt]
    exact h_loc_18550 r
  · intro t ht
    rw [hg t (hfin.mem_toFinset.1 ht)]
    exact finite_criterion_of_specialization t (hfin.mem_toFinset.1 ht)

theorem adjoin_inv_eq_adjoin_2 {K F : Type} [Field K] [Field F] [Algebra K F] (g : F) :
    K⟮g⁻¹⟯ = K⟮g⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self K g)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self K g⁻¹)

theorem finite_extension_place_family {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, Place_1 K (u t)) (h1 : ∀ t, ∃ f, sum_109 (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, Place_1 K v → (∃ f, sum_109 (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1)
    (z : F) (hz : z ∉ Set.range (algebraMap K F)) :
    {t | u t z < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t z < 1), sum_109 (u t z) = (finrank K⟮z⟯ F : ℤ) := by
  obtain ⟨hzt, hzf⟩ := finite_over_nonconstant_adjoin x hx hfin z hz
  obtain ⟨φ, h_loc_6306, hφc, hφ⟩ := exists_ratfunc_hom_of_transcendental z hzt hzf
  letI : Algebra (RatFunc K) F := φ.toAlgebra
  obtain ⟨hfd, hrk⟩ := hφ
  letI : Algebra K[X] F :=
    ((algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  haveI : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun c => (hφc c).symm)
  haveI : FunctionField K F := hfd
  have hX : algebraMap K[X] F X = z := by
    show φ (algebraMap K[X] (RatFunc K) X) = z
    rw [RatFunc.algebraMap_X, h_loc_6306]
  have hG := function_field_place_family T u hP h1 hd hc
  rw [hX, hrk] at hG
  exact hG

theorem finite_extension_place_family_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, Place_1 K (u t)) (h1 : ∀ t, ∃ f, sum_109 (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, Place_1 K v → (∃ f, sum_109 (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    ∀ g : F, g ≠ 0 → {t | sum_109 (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, sum_109 (u t g) = 0 := by
  intro g hg0
  by_cases mem_bot_of_is_algebraic : g ∈ Set.range (algebraMap K F)
  · obtain ⟨c, rfl⟩ := mem_bot_of_is_algebraic
    have h0 : ∀ t, sum_109 (u t (algebraMap K F c)) = 0 := fun t => (hP t).2 c
    simp [h0]
  have h_cont_32 : g⁻¹ ∉ Set.range (algebraMap K F) := by
    rintro ⟨c, hc'⟩
    exact mem_bot_of_is_algebraic ⟨c⁻¹, by rw [map_inv₀, hc', inv_inv]⟩
  obtain ⟨hA, hsA⟩ := finite_extension_place_family x hx hfin T u hP h1 hd hc g mem_bot_of_is_algebraic
  obtain ⟨hB, hsB⟩ := finite_extension_place_family x hx hfin T u hP h1 hd hc g⁻¹ h_cont_32
  rw [adjoin_inv_eq_adjoin_2] at hsB
  have hinv : ∀ t, sum_109 (u t g⁻¹) = -sum_109 (u t g) := fun t => by
    rw [map_inv₀]; exact (lex_coordinates_inv _).2
  have hlt : ∀ t, u t g < 1 ↔ 0 < sum_109 (u t g) := fun t =>
    lt_one_iff_order_pos_1 ((Valuation.ne_zero_iff _).2 hg0) ((hP t).1 g)
  have hlt' : ∀ t, u t g⁻¹ < 1 ↔ sum_109 (u t g) < 0 := fun t => by
    rw [lt_one_iff_order_pos_1 ((Valuation.ne_zero_iff _).2 (inv_ne_zero hg0)) ((hP t).1 _),
      hinv]
    omega
  have h_loc_4613 : {t | sum_109 (u t g) ≠ 0} = {t | u t g < 1} ∪ {t | u t g⁻¹ < 1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, hlt, hlt']
    omega
  refine ⟨h_loc_4613 ▸ hA.union hB, ?_⟩
  have hdis : Disjoint {t | u t g < 1} {t | u t g⁻¹ < 1} := by
    rw [Set.disjoint_left]
    intro t h h'
    have a := (hlt t).1 h
    have b := (hlt' t).1 h'
    omega
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ ({t | u t g < 1} ∪ {t | u t g⁻¹ < 1})
    (fun t ht => by simp only [Set.mem_univ, true_iff, ← h_loc_4613]; exact ht),
    finsum_mem_union hdis hA hB]
  have eB : ∑ᶠ t ∈ {t | u t g⁻¹ < 1}, sum_109 (u t g) = -∑ᶠ t ∈ {t | u t g⁻¹ < 1}, sum_109 (u t g⁻¹) := by
    rw [← finsum_mem_neg_distrib _ hB]
    exact finsum_mem_congr rfl (fun t _ => by rw [hinv, neg_neg])
  rw [eB]
  simp only [Set.mem_ofPred_eq]
  rw [hsA, hsB]
  ring

end padic_derivation_estimate


theorem padic_derivation_estimate (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : valuation_extension_condition_12 p l) (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivation D)
    (hE : ∀ i : WittCoordinateLift α, IsIntegralPlanePresentation (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) (witt_lift_equation i))
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i))
    (hP : ∀ i : WittCoordinateLift α, respects_degree_bound (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i))
    (w : WittCoordinateLift α → Valuation F Γ) (hw : ∀ i : WittCoordinateLift α, (H i).Germ true (w i)) (hwa : ∀ i : WittCoordinateLift α, WeightedFiberEstimate p (w i) ((H i).δ 0))
    (hwv : ∀ (i : WittCoordinateLift α) g, ∃ t : PadicAlgCl p, eta_100 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : WittCoordinateLift α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, {i | sum_109 (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, sum_109 (w i g) = 0 := by
  have hA := tate_coordinates_transcendental p F D α x y hD
  exact tate_nonzero_y_local_bound p F D l α x y hA.1 H hH w hw
    (tate_place_extension p F D l α x y hl hD h1 h2 hF hE H hH hP)
    (fun T u h_loc_14659 h_loc_20071 hdu hcu => padic_derivation_estimate.finite_extension_place_family_1 x hD.free
      (Module.finite_of_finrank_eq_succ hA.2.2.2.1) T u h_loc_14659 h_loc_20071 hdu hcu)

theorem lexicographic_le_one_criterion {γ : Γ} (h : γ ≠ 0) :
    γ ≤ 1 ↔ eta_100 γ < 0 ∨ (eta_100 γ = 0 ∧ 0 ≤ sum_109 γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    change Multiplicative.toAdd m ≤ (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.le_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ ≤ (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem lt_one_iff_log_or_order {γ : Γ} (h : γ ≠ 0) :
    γ < 1 ↔ eta_100 γ < 0 ∨ (eta_100 γ = 0 ∧ 0 < sum_109 γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    change Multiplicative.toAdd m < (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.lt_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ < (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem tate_place_comparison (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : valuation_extension_condition_12 p l) (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivation D)
    (hE : ∀ i : WittCoordinateLift α, IsIntegralPlanePresentation (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) (witt_lift_equation i))
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i))
    (hP : ∀ i : WittCoordinateLift α, respects_degree_bound (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i))
    (w : WittCoordinateLift α → Valuation F Γ) (hw : ∀ i : WittCoordinateLift α, (H i).Germ true (w i)) (hwa : ∀ i : WittCoordinateLift α, WeightedFiberEstimate p (w i) ((H i).δ 0))
    (hwv : ∀ (i : WittCoordinateLift α) g, ∃ t : PadicAlgCl p, eta_100 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : WittCoordinateLift α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, (∀ i, w i g ≤ 1) → ∃ c : PadicAlgCl p, associated_valuation (w none) (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  have h_loc_24041 := fun i => integral_plane_presentation_criterion p F D l (local_parameter x y i) (lift_coordinate_factor x y i) (witt_lift_equation i) (hE i) (H i) (hH i) (w i)
    (hw i)
  have hG := tate_extension_estimate p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  have hS := padic_derivation_estimate p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  intro g hg
  by_cases hlt : eta_100 (w none g) < 0
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact associated_valuation_lt_one_of_negative_weight (w none) hlt
  obtain ⟨t, ht⟩ := hwr none g (hg none)
  refine ⟨t, ?_⟩
  by_cases h0 : g - algebraMap (PadicAlgCl p) F t = 0
  · rw [h0, associated_valuation_eq_bound, map_zero, map_zero]
    exact zero_lt_one
  apply associated_valuation_lt_one_of_negative_weight
  by_contra hnl
  have form_nonneg_of_mem : w none (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 h0
  obtain ⟨hlo_200, finite_criterion_of_specialization⟩ : eta_100 (w none (g - algebraMap (PadicAlgCl p) F t)) = 0 ∧
      0 < sum_109 (w none (g - algebraMap (PadicAlgCl p) F t)) := by
    rcases (lt_one_iff_log_or_order form_nonneg_of_mem).1 ht with h3 | h3
    · exact absurd h3 hnl
    · exact h3
  have height_comparison_of_auxiliary_hypotheses : w none (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    have := (w none).map_sub g (g - algebraMap (PadicAlgCl p) F t)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le (hg none) ht.le)
  have hti : ∀ i, w i (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro i
    by_cases exc_101 : algebraMap (PadicAlgCl p) F t = 0
    · rw [exc_101, map_zero]; exact zero_le
    have hn1 : w none (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 exc_101
    have hni : w i (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 exc_101
    have hle : eta_100 (w none (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      rcases (lexicographic_le_one_criterion hn1).1 height_comparison_of_auxiliary_hypotheses with h3 | h3
      · exact h3.le
      · exact h3.1.le
    have heq : eta_100 (w i (algebraMap (PadicAlgCl p) F t)) =
        eta_100 (w none (algebraMap (PadicAlgCl p) F t)) := by
      rw [((h_loc_24041 i).1 t).1, ((h_loc_24041 none).1 t).1]
    rw [lexicographic_le_one_criterion hni, heq, ((h_loc_24041 i).1 t).2]
    rcases hle.lt_or_eq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, le_rfl⟩
  have hnn : ∀ i, 0 ≤ sum_109 (w i (g - algebraMap (PadicAlgCl p) F t)) := by
    intro i
    have hle : w i (g - algebraMap (PadicAlgCl p) F t) ≤ 1 :=
      ((w i).map_sub _ _).trans (max_le (hg i) (hti i))
    have hni : w i (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 h0
    have hli : eta_100 (w i (g - algebraMap (PadicAlgCl p) F t)) = 0 := by
      rw [hG i none]; exact hlo_200
    rcases (lexicographic_le_one_criterion hni).1 hle with h3 | h3
    · rw [hli] at h3; exact absurd h3 (lt_irrefl 0)
    · exact h3.2
  have hpos := finsum_pos (f := fun i => sum_109 (w i (g - algebraMap (PadicAlgCl p) F t))) hnn
    ⟨none, finite_criterion_of_specialization⟩ (hS _).1
  rw [(hS _).2] at hpos
  exact lt_irrefl 0 hpos

theorem value_eq_log_neg_order (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_neg]
    rfl

theorem place_map_eq_one_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 hc
  rw [value_eq_log_neg_order _ h0, hu.1, hu.2 c, neg_zero]
  rfl

theorem valuation_algebra_map_le_one_of_place_2 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_map_eq_one_of_ne_zero hu hc).le

theorem place_lt_one_of_order_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) {g : F} (finite_criterion_of_specialization : sum_109 (u g) = 1) : u g < 1 := by
  have h0 : u g ≠ 0 := by
    intro h; rw [h] at finite_criterion_of_specialization; simp [sum_109] at finite_criterion_of_specialization
  rw [value_eq_log_neg_order _ h0, hu.1 g, finite_criterion_of_specialization, show (1 : Γ) = ((Multiplicative.ofAdd
    (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe,
    Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, by norm_num⟩

theorem valuation_mul_lt_one_of_lt_of_le_1 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b ≤ 1) : u (a * b) < 1 := by
  rw [map_mul]
  calc u a * u b ≤ u a * 1 := mul_le_mul_right hb _
    _ < 1 := by rw [mul_one]; exact ha

theorem valuation_sub_lt_one_5 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b < 1) : u (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact u.map_add_lt ha (by rwa [Valuation.map_neg])

theorem valuation_add_le_one {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a + b) ≤ 1 :=
  (u.map_add a b).trans (max_le ha hb)

theorem valuation_mul_le_one_2 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem valuation_pow_sub_lt_one {F : Type} [Field F] {u : Valuation F Γ} {s t : F} (hs : u s ≤ 1)
    (ht : u t ≤ 1) (h : u (s - t) < 1) : ∀ n : ℕ, u (s ^ n - t ^ n) < 1
  | 0 => by simp
  | n + 1 => by
    have e : s ^ (n + 1) - t ^ (n + 1) = (s ^ n - t ^ n) * s + (s - t) * t ^ n := by ring
    rw [e]
    refine u.map_add_lt (valuation_mul_lt_one_of_lt_of_le_1 (valuation_pow_sub_lt_one hs ht h n) hs)
      (valuation_mul_lt_one_of_lt_of_le_1 h ?_)
    rw [map_pow]; exact pow_le_one' ht n

theorem aeval_sub_eval_lt_one_1 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1) (q : K[X]) :
    u (aeval s q - algebraMap K F (q.eval s1)) < 1 := by
  have hs : u s ≤ 1 := by
    have e : s = (s - algebraMap K F s1) + algebraMap K F s1 := by ring
    rw [e]; exact valuation_add_le_one h.le (valuation_algebra_map_le_one_of_place_2 hu s1)
  induction q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : aeval s (P + Q) - algebraMap K F ((P + Q).eval s1) =
        (aeval s P - algebraMap K F (P.eval s1)) + (aeval s Q - algebraMap K F (Q.eval s1)) := by
      rw [map_add, eval_add, map_add]; ring
    rw [e]; exact u.map_add_lt hP hQ
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, map_mul, map_pow, ← mul_sub, mul_comm]
    exact valuation_mul_lt_one_of_lt_of_le_1 (valuation_pow_sub_lt_one hs (valuation_algebra_map_le_one_of_place_2 hu s1) h n)
      (valuation_algebra_map_le_one_of_place_2 hu c)

theorem place_aeval_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1)
    (q : K[X]) : u (aeval s q) ≤ 1 := by
  have e : aeval s q = (aeval s q - algebraMap K F (q.eval s1)) + algebraMap K F (q.eval s1) := by
    ring
  rw [e]
  exact valuation_add_le_one (aeval_sub_eval_lt_one_1 hu h q).le (valuation_algebra_map_le_one_of_place_2 hu _)

theorem order_eq_zero_of_integral_inv {F : Type} [Field F] {u : Valuation F Γ} {g : F} (h1 : u g ≤ 1)
    (h2 : u g⁻¹ ≤ 1) : sum_109 (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, sum_109]
  have hp : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have h3 : u g = 1 := by
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have h4 := mul_le_mul_right h2 (u g)
    rw [hp, mul_one] at h4
    exact lt_irrefl _ (lt_of_le_of_lt h4 hlt)
  rw [h3]
  rfl

theorem exists_finite_exceptional_fibers {K F : Type} [Field K] [Field F] [Algebra K F] (s : F)
    (hs : 0 < Module.finrank K⟮s⟯ F) (h : F) :
    ∃ R : Finset K, ∀ u : Valuation F Γ, Place_1 K u → ∀ s1 : K, s1 ∉ R →
      u (s - algebraMap K F s1) < 1 → u h ≤ 1 := by
  have : Module.Finite K⟮s⟯ F := Module.finite_of_finrank_pos hs
  have hi : IsIntegral K⟮s⟯ h := IsIntegral.of_finite K⟮s⟯ h
  have h_monic_17 : (minpoly K⟮s⟯ h).Monic := minpoly.monic hi
  have exi_115 : aeval h (minpoly K⟮s⟯ h) = 0 := minpoly.aeval _ _
  have hn : 0 < (minpoly K⟮s⟯ h).natDegree := minpoly.natDegree_pos hi
  have h_loc_19293 : ∀ j, ∃ r q : K[X], (((minpoly K⟮s⟯ h).coeff j : K⟮s⟯) : F) = aeval s r / aeval s q :=
    fun j => (IntermediateField.mem_adjoin_simple_iff K _).1 ((minpoly K⟮s⟯ h).coeff j).2
  choose r q hrq using h_loc_19293
  refine ⟨(Finset.range (minpoly K⟮s⟯ h).natDegree).biUnion fun j => (q j).roots.toFinset, ?_⟩
  intro u hu s1 hs1 hu1
  have h_loc_16179 : ∀ j ∈ Finset.range (minpoly K⟮s⟯ h).natDegree,
      u (algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff j)) ≤ 1 := by
    intro j hj
    rw [IntermediateField.algebraMap_apply, hrq j, map_div₀]
    by_cases hq : q j = 0
    · simp [hq]
    have eva_108 : (q j).eval s1 ≠ 0 := by
      intro h0
      exact hs1 (Finset.mem_biUnion.2 ⟨j, hj, Multiset.mem_toFinset.2 ((mem_roots hq).2 h0)⟩)
    have tangent_size_one_of_height_axioms : u (aeval s (q j)) = 1 := by
      rw [← place_map_eq_one_of_ne_zero hu eva_108]
      refine u.map_eq_of_sub_lt ?_
      rw [place_map_eq_one_of_ne_zero hu eva_108]
      exact aeval_sub_eval_lt_one_1 hu hu1 _
    rw [tangent_size_one_of_height_axioms, div_one]
    exact place_aeval_le_one hu hu1 _
  by_contra hgt
  push Not at hgt
  rw [h_monic_17.as_sum] at exi_115
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at exi_115
  set n := (minpoly K⟮s⟯ h).natDegree with hnd
  have hsum : u (∑ i ∈ Finset.range n, algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff i) * h ^ i) ≤
      u h ^ (n - 1) := by
    apply u.map_sum_le
    intro i hi
    rw [map_mul, map_pow]
    calc _ ≤ 1 * u h ^ i := mul_le_mul_left (h_loc_16179 i hi) _
      _ = u h ^ i := one_mul _
      _ ≤ u h ^ (n - 1) := pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.1 hi; omega)
  have heq := eq_neg_of_add_eq_zero_left exi_115
  have h5 : u h ^ (n - 1) * u h ≤ u h ^ (n - 1) * 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, mul_one, ← map_pow, heq, Valuation.map_neg]
    exact hsum
  have abv_100 : u h ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hgt))
  exact absurd (le_of_mul_le_mul_left h5 (zero_lt_iff.2 abv_100)) (not_le.2 hgt)

theorem tate_equation_of_close_coordinates {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) {α x1 mixed_anticommutator_eq_scaled_delta : K} {x y : F}
    (he : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hx : u (x - algebraMap K F x1) < 1) (hy : u (y - algebraMap K F mixed_anticommutator_eq_scaled_delta) < 1) :
    mixed_anticommutator_eq_scaled_delta ^ 2 + α * x1 * mixed_anticommutator_eq_scaled_delta + mixed_anticommutator_eq_scaled_delta = x1 ^ 3 := by
  by_contra eva_108
  have hc : mixed_anticommutator_eq_scaled_delta ^ 2 + α * x1 * mixed_anticommutator_eq_scaled_delta + mixed_anticommutator_eq_scaled_delta - x1 ^ 3 ≠ 0 := sub_ne_zero.2 eva_108
  have h1 := place_map_eq_one_of_ne_zero hu hc
  have hle := valuation_algebra_map_le_one_of_place_2 (F := F) hu
  have hxl : u x ≤ 1 := by
    have e : x = (x - algebraMap K F x1) + algebraMap K F x1 := by ring
    rw [e]; exact valuation_add_le_one hx.le (hle x1)
  have uniform_points_of_field_descent : u y ≤ 1 := by
    have e : y = (y - algebraMap K F mixed_anticommutator_eq_scaled_delta) + algebraMap K F mixed_anticommutator_eq_scaled_delta := by ring
    rw [e]; exact valuation_add_le_one hy.le (hle mixed_anticommutator_eq_scaled_delta)
  have e : algebraMap K F (mixed_anticommutator_eq_scaled_delta ^ 2 + α * x1 * mixed_anticommutator_eq_scaled_delta + mixed_anticommutator_eq_scaled_delta - x1 ^ 3) =
      -((y - algebraMap K F mixed_anticommutator_eq_scaled_delta) * (y + algebraMap K F mixed_anticommutator_eq_scaled_delta) +
        ((x - algebraMap K F x1) * y + (y - algebraMap K F mixed_anticommutator_eq_scaled_delta) * algebraMap K F x1) *
          algebraMap K F α + (y - algebraMap K F mixed_anticommutator_eq_scaled_delta) -
        (x - algebraMap K F x1) * (x ^ 2 + x * algebraMap K F x1 + algebraMap K F x1 ^ 2)) := by
    simp only [map_sub, map_add, map_mul, map_pow]
    linear_combination he
  have hlt : u (algebraMap K F (mixed_anticommutator_eq_scaled_delta ^ 2 + α * x1 * mixed_anticommutator_eq_scaled_delta + mixed_anticommutator_eq_scaled_delta - x1 ^ 3)) < 1 := by
    rw [e, Valuation.map_neg]
    refine valuation_sub_lt_one_5 (u.map_add_lt (u.map_add_lt ?_ ?_) hy) ?_
    · exact valuation_mul_lt_one_of_lt_of_le_1 hy (valuation_add_le_one uniform_points_of_field_descent (hle mixed_anticommutator_eq_scaled_delta))
    · exact valuation_mul_lt_one_of_lt_of_le_1 (u.map_add_lt (valuation_mul_lt_one_of_lt_of_le_1 hx uniform_points_of_field_descent)
        (valuation_mul_lt_one_of_lt_of_le_1 hy (hle x1))) (hle α)
    · refine valuation_mul_lt_one_of_lt_of_le_1 hx (valuation_add_le_one (valuation_add_le_one ?_
        (valuation_mul_le_one_2 hxl (hle x1))) ?_)
      · rw [map_pow]; exact pow_le_one' hxl 2
      · rw [map_pow]; exact pow_le_one' (hle x1) 2
  rw [h1] at hlt
  exact lt_irrefl _ hlt

theorem tate_local_place_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : valuation_extension_condition_12 p l) (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivation D)
    (hE : ∀ i : WittCoordinateLift α, IsIntegralPlanePresentation (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) (witt_lift_equation i))
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i))
    (hP : ∀ i : WittCoordinateLift α, respects_degree_bound (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i)) :
    ∀ g : F, {i : WittCoordinateLift α | ∃ a, GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ sum_109 ((H i).u a g) ≠ 0}.Finite := by
  intro g
  obtain ⟨-, -, -, hx2, h_loc_18248, -⟩ := tate_coordinates_transcendental p F D α x y hD
  obtain ⟨h_arg_5267, h_loc_9363⟩ := exists_finite_exceptional_fibers x (by rw [hx2]; norm_num) g
  obtain ⟨h_arg_5474, h_arg_425⟩ := exists_finite_exceptional_fibers x (by rw [hx2]; norm_num) g⁻¹
  obtain ⟨h_arg_6365, h_arg_256⟩ := exists_finite_exceptional_fibers y (by rw [h_loc_18248]; norm_num) g
  obtain ⟨h_arg_11401, h_arg_7278⟩ := exists_finite_exceptional_fibers y (by rw [h_loc_18248]; norm_num) g⁻¹
  let f : PadicAlgCl p × PadicAlgCl p → WittCoordinateLift α := fun P =>
    if h : P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1 then
      some (Quotient.mk (differential_family_estimate α) ⟨P, h⟩) else none
  refine Set.Finite.subset ((((h_arg_5267 ∪ h_arg_5474) ×ˢ (h_arg_6365 ∪ h_arg_11401) : Finset _).finite_toSet.image f).insert
    none) ?_
  rintro (_ | q) ⟨a, ha, finite_criterion_of_specialization⟩
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  have mat_106 := ((H (some q)).place a ha).1
  have key : ∀ x1 mixed_anticommutator_eq_scaled_delta : PadicAlgCl p,
      (H (some q)).u a (x - algebraMap (PadicAlgCl p) F x1) < 1 →
      (H (some q)).u a (y - algebraMap (PadicAlgCl p) F mixed_anticommutator_eq_scaled_delta) < 1 →
      ‖x1 - (rep q).1‖ < 1 → ‖mixed_anticommutator_eq_scaled_delta - (rep q).2‖ < 1 →
      some q ∈ f '' ↑((h_arg_5267 ∪ h_arg_5474) ×ˢ (h_arg_6365 ∪ h_arg_11401)) := by
    intro x1 mixed_anticommutator_eq_scaled_delta hx hy hx0 hy0
    have hx1 : x1 ∈ h_arg_5267 ∪ h_arg_5474 := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact finite_criterion_of_specialization (order_eq_zero_of_integral_inv (h_loc_9363 _ mat_106 x1 hn.1 hx) (h_arg_425 _ mat_106 x1 hn.2 hx))
    have hy1 : mixed_anticommutator_eq_scaled_delta ∈ h_arg_6365 ∪ h_arg_11401 := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact finite_criterion_of_specialization (order_eq_zero_of_integral_inv (h_arg_256 _ mat_106 mixed_anticommutator_eq_scaled_delta hn.1 hy) (h_arg_7278 _ mat_106 mixed_anticommutator_eq_scaled_delta hn.2 hy))
    have hc := tate_equation_of_close_coordinates mat_106 hD.eq hx hy
    have hnx : ‖x1‖ ≤ 1 := by
      calc ‖x1‖ = ‖(x1 - (rep q).1) + (rep q).1‖ := by rw [sub_add_cancel]
        _ ≤ max ‖x1 - (rep q).1‖ ‖(rep q).1‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hx0.le q.out.2.2.1
    have hny : ‖mixed_anticommutator_eq_scaled_delta‖ ≤ 1 := by
      calc ‖mixed_anticommutator_eq_scaled_delta‖ = ‖(mixed_anticommutator_eq_scaled_delta - (rep q).2) + (rep q).2‖ := by rw [sub_add_cancel]
        _ ≤ max ‖mixed_anticommutator_eq_scaled_delta - (rep q).2‖ ‖(rep q).2‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hy0.le q.out.2.2.2
    refine ⟨(x1, mixed_anticommutator_eq_scaled_delta), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx1, hy1⟩), ?_⟩
    have wed_100 : (mixed_anticommutator_eq_scaled_delta ^ 2 + α * x1 * mixed_anticommutator_eq_scaled_delta + mixed_anticommutator_eq_scaled_delta = x1 ^ 3 ∧ ‖x1‖ ≤ 1 ∧ ‖mixed_anticommutator_eq_scaled_delta‖ ≤ 1) := ⟨hc, hnx, hny⟩
    have hrel : (differential_family_estimate α).r ⟨(x1, mixed_anticommutator_eq_scaled_delta), wed_100⟩ q.out := ⟨hx0, hy0⟩
    have hq : Quotient.mk (differential_family_estimate α) ⟨(x1, mixed_anticommutator_eq_scaled_delta), wed_100⟩ = q :=
      (Quotient.sound hrel).trans (Quotient.out_eq q)
    dsimp only [f]
    rw [dif_pos wed_100, hq]
  obtain ⟨t, ht, hut⟩ := (hH (some q)).value a ha
  have hz : (H (some q)).u a (local_parameter x y (some q : WittCoordinateLift α) - algebraMap (PadicAlgCl p) F a) < 1 :=
    place_lt_one_of_order_one mat_106 ((H (some q)).place a ha).2
  by_cases hc : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
  · have specialize_integer_variables : local_parameter x y (some q : WittCoordinateLift α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [local_parameter, if_pos hc]
    have eη : lift_coordinate_factor x y (some q : WittCoordinateLift α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [lift_coordinate_factor, if_pos hc]
    refine key ((rep q).1 + a) ((rep q).2 + t) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          local_parameter x y (some q : WittCoordinateLift α) - algebraMap (PadicAlgCl p) F a := by
        rw [specialize_integer_variables, map_add, sub_sub]
      rw [e]; exact hz
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          lift_coordinate_factor x y (some q : WittCoordinateLift α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · rw [add_sub_cancel_left]; exact ha.1
    · rw [add_sub_cancel_left]; exact ht
  · have specialize_integer_variables : local_parameter x y (some q : WittCoordinateLift α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [local_parameter, if_neg hc]
    have eη : lift_coordinate_factor x y (some q : WittCoordinateLift α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [lift_coordinate_factor, if_neg hc]
    refine key ((rep q).1 + t) ((rep q).2 + a) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          lift_coordinate_factor x y (some q : WittCoordinateLift α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          local_parameter x y (some q : WittCoordinateLift α) - algebraMap (PadicAlgCl p) F a := by
        rw [specialize_integer_variables, map_add, sub_sub]
      rw [e]; exact hz
    · rw [add_sub_cancel_left]; exact ht
    · rw [add_sub_cancel_left]; exact ha.1

theorem eq_one_of_vanishing_coordinates {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem place_algebra_map_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  eq_one_of_vanishing_coordinates ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem place_algebra_map_le_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_algebra_map_eq_one hu hc).le

theorem unit_valuation_aeval {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine place_algebra_map_eq_one hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have height_ratio_le := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at height_ratio_le; exact hP height_ratio_le.symm
    have exists_weighted_homogeneous_monic_relation : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← height_ratio_le, map_mul, map_mul, ih _ exists_weighted_homogeneous_monic_relation hQ]
    simp [hx]

theorem adjoin_place_bound {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, unit_valuation_aeval   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (unit_valuation_aeval        hu hx _ r rfl hr).le

theorem lt_left_mul_of_one_lt {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem finite_extension_value_le_one {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have eva_108 : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) eva_108 (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (adjoin_place_bound hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact lt_left_mul_of_one_lt (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem finite_extension_order_vanishes {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : sum_109 (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, sum_109]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := finite_extension_value_le_one hu           hx hfin g
    have hle' := finite_extension_value_le_one hu          hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra eva_108
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle eva_108) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [sum_109]
    rfl

theorem lt_one_of_mul_lt_right_2 {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem lt_one_or_lt_one_of_mul {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem exists_conjugate_tate_roots {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem tate_place_classification (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : valuation_extension_condition_12 p l) (hD : TateNormalFormCoordinates D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : RegularDerivation D)
    (hE : ∀ i : WittCoordinateLift α, IsIntegralPlanePresentation (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) (witt_lift_equation i))
    (H : ∀ i : WittCoordinateLift α, AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p)) (hH : ∀ i : WittCoordinateLift α, (H i).toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i))
    (hP : ∀ i : WittCoordinateLift α, respects_degree_bound (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i)) :
    ∀ u : Valuation F Γ, Place_1 (PadicAlgCl p) u → (∃ g, sum_109 (u g) ≠ 0) →
      ∃ (i : WittCoordinateLift α) (a : PadicAlgCl p), GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : WittCoordinateLift α) (a : PadicAlgCl p), GeneratedFunctionAlgebra (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := place_algebra_map_le_one hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra eva_108
      push Not at eva_108
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (place_algebra_map_le_one hu a)))
          (eva_108 a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(tate_coordinates_transcendental p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (finite_extension_order_vanishes hu hx' hfin g)
    have coefficient_linear_map_3 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' coefficient_linear_map_3))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (lt_left_mul_of_one_lt hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨evr_100, blm_100, hb1, hb2, hsum, h_loc_11134⟩ := exists_conjugate_tate_roots α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) h_loc_11134
    simp only [map_mul, map_neg, map_pow] at hP
    have height_bound_prod : (y - algebraMap (PadicAlgCl p) F evr_100) * (y - algebraMap (PadicAlgCl p) F blm_100) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have h_mem_588 : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (place_algebra_map_le_one hu a)
        · rw [← map_pow]; exact place_algebra_map_le_one hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F evr_100) *
        (y - algebraMap (PadicAlgCl p) F blm_100)) < 1 := by
      rw [height_bound_prod, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_mem_588) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (place_algebra_map_le_one hu b))
    obtain ⟨b, hb, h_ne_zero_121⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases lt_one_or_lt_one_of_mul (hyb evr_100) (hyb blm_100) hlt with h | h
      · exact ⟨evr_100, hb1, h⟩
      · exact ⟨blm_100, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : padic_point_fiber α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (differential_family_estimate α) := Quotient.mk (differential_family_estimate α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := differential_family_estimate α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have specialize_coefficients : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [local_parameter, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [lift_coordinate_factor, hs, ↓reduceIte]
          rw [specialize_coefficients]; exact h_ne_zero_121
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [local_parameter, hs, ↓reduceIte]
          rw [specialize_coefficients]; exact h_ne_zero_121
        · simp only [lift_coordinate_factor, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with harnack_imaginary_part | harnack_imaginary_part
        · exact hab ⟨harnack_imaginary_part, hc.trans (max_le harnack_imaginary_part le_rfl)⟩
        · rw [max_eq_left harnack_imaginary_part.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos harnack_imaginary_part) 2) (sub_pos.2 harnack_imaginary_part)]
      have h_loc_12395 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h_loc_12395; exact absurd h_loc_12395 (not_lt.2 zero_le_one)
      have valuation_polynomial_data : u (algebraMap (PadicAlgCl p) F b) = 1 := place_algebra_map_eq_one hu analytic_polynomial_condition_of_special_linear
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).2 analytic_polynomial_condition_of_special_linear
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [valuation_polynomial_data]; exact h_ne_zero_121), valuation_polynomial_data]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one h_loc_12395)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h_loc_12395
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, valuation_polynomial_data, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, valuation_polynomial_data, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_algebra_map_le_one hu a)) h_ne_zero_121
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, valuation_polynomial_data, one_mul, div_one, Valuation.map_sub_swap]
        exact h_ne_zero_121
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have coefficient_linear_map_3 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' coefficient_linear_map_3 hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (lt_left_mul_of_one_lt hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_right_2 (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_right_2 (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

theorem prime_valuation_property_1 : prime_valuation_bound_of_cover_and_local_sections := by
  intro hC hG hU h_finite_128 p _ F _ _ D l α x y hl hD h1 h2
  have h_loc_8971 : α ^ 3 ≠ 27 := by
    intro h; rw [h, sub_self, norm_zero] at h2; exact zero_ne_one h2
  have h_loc_24952 : RegularDerivation D := h_finite_128 p F D α x y hD h_loc_8971
  obtain ⟨hy0, field_condition_of_dehomogenization_1, hzt, hx2, h_loc_18248, hz2⟩ := tate_coordinates_transcendental p F D α x y hD
  have h_mem_1411 : ∀ i : WittCoordinateLift α, IsIntegralPlanePresentation (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) (witt_lift_equation i) ∧ D (local_parameter x y i) ≠ 0 := by
    rintro (_ | q)
    · exact tate_transcendental_parameter_bound p F D α x y hD h1 hy0 hzt hx2 hz2
    · exact tate_good_reduction_quotient p F D α x y hD h1 h2 q field_condition_of_dehomogenization_1 hx2 h_loc_18248
        (tate_partial_norm_eq_one p α _ _ h1 h2 q.out.2.1 q.out.2.2.1 q.out.2.2.2)
  have hch : ∀ i : WittCoordinateLift α, ∃ H : AnalyticLocalSection l D (local_parameter x y i) (0 : PadicAlgCl p),
      H.toFermionicVacuumRelations.AuxiliarySizeBounds (lift_coordinate_factor x y i) ∧ respects_degree_bound (local_parameter x y i) (0 : PadicAlgCl p) (lift_coordinate_factor x y i) :=
    fun i => hC p F D l (local_parameter x y i) 0 (lift_coordinate_factor x y i) (witt_lift_equation i) hl (h_mem_1411 i).1 (h_mem_1411 i).2
  choose H h_loc_6203 hHp using hch
  have hgm : ∀ i : WittCoordinateLift α, ∃ w, (H i).Germ true w ∧ WeightedFiberEstimate p w ((H i).δ 0) ∧
      (∀ g, ∃ t : PadicAlgCl p, eta_100 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
      ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap (PadicAlgCl p) F t) < 1 :=
    fun i => hG p F D l (local_parameter x y i) 0 (H i) true (fun h => absurd h (by simp))
  choose w h_loc_7995 hwa hwv hwr using hgm
  have number_field_polynomial_4 := fun i => (h_mem_1411 i).1
  have has_independent_restrictions := fun i => integral_plane_presentation_criterion p F D l (local_parameter x y i) (lift_coordinate_factor x y i) (witt_lift_equation i) (number_field_polynomial_4 i) (H i) (h_loc_6203 i) (w i) (h_loc_7995 i)
  have hsize := tate_extension_estimate p F D l α x y hl hD h1 h2 h_loc_24952 number_field_polynomial_4 H h_loc_6203 hHp w h_loc_7995 hwa hwv hwr
  have h_loc_14990 : ∀ i, associated_valuation (w i) = associated_valuation (w none) := fun i => associated_valuation_ext _ _ (hsize i none)
  have hsum := padic_derivation_estimate p F D l α x y hl hD h1 h2 h_loc_24952 number_field_polynomial_4 H h_loc_6203 hHp w h_loc_7995 hwa hwv hwr
  have hreg := tate_place_comparison p F D l α x y hl hD h1 h2 h_loc_24952 number_field_polynomial_4 H h_loc_6203 hHp w h_loc_7995 hwa hwv hwr
  have h_loc_4868 := tate_valuation_extension p F D l α x y hl hD h1 h2 h_loc_24952 number_field_polynomial_4 H h_loc_6203 hHp
  have h_loc_20058 := tate_local_place_bound p F D l α x y hl hD h1 h2 h_loc_24952 number_field_polynomial_4 H h_loc_6203 hHp
  have szp_100 := tate_place_classification p F D l α x y hl hD h1 h2 h_loc_24952 number_field_polynomial_4 H h_loc_6203 hHp
  have h_le_1616 : WeightedFiberEstimate p (associated_valuation (w none)) ((H none).δ 0) := weighted_estimate_associated (hwa none)
  have h_loc_18716 : associated_valuation (w none) (p : F) < 1 := by
    apply associated_valuation_lt_one_of_negative_weight
    have hp := ((has_independent_restrictions none).1 (p : PadicAlgCl p)).1
    rw [map_natCast] at hp
    rw [hp]
    have hlt : ‖(p : PadicAlgCl p)‖ < 1 := by
      have := PadicAlgCl.norm_extends p (p : ℚ_[p])
      rw [map_natCast] at this
      rw [this]; exact Padic.norm_p_lt_one
    have hpos : 0 < ‖(p : PadicAlgCl p)‖ := by
      rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact Real.log_neg hpos hlt
  have h_loc_2985 : ∀ i : WittCoordinateLift α, ∃ φ : F, ∀ g, associated_valuation (w none) ((H i).δ 0 g - (H none).δ 0 g - φ * D g) ≤
      associated_valuation (w none) (p : F) * associated_valuation (w none) g := by
    intro i
    have h_loc_19952 : WeightedFiberEstimate p (associated_valuation (w none)) ((H i).δ 0) := by
      rw [← h_loc_14990 i]; exact weighted_estimate_associated (hwa i)
    exact hU p F D (local_parameter x y none) (lift_coordinate_factor x y none) (witt_lift_equation none) (associated_valuation (w none)) ((H none).δ 0) ((H i).δ 0)
      (h_mem_1411 none).1 (hHp none) (h_mem_1411 none).2 (order_associated_valuation _)
      (fun t => by rw [log_associated_valuation]; exact ((has_independent_restrictions none).1 t).1) (has_independent_restrictions none).2.1 (has_independent_restrictions none).2.2
      h_le_1616 h_loc_19952 (fun t => by rw [(H none).algebraic_relation_of_cofinite_specializations, (H i).algebraic_relation_of_cofinite_specializations])
  let S0 : DirectionalValuationData p (PadicAlgCl p) F D :=
    { wei_121 := associated_valuation (w none)
      δ0 := (H none).δ 0
      Dir := WittCoordinateLift α
      w := w
      δ := fun i => (H i).δ 0
      small := h_loc_18716
      sum_compl_eq_zero_1 := order_associated_valuation _
      size := fun i g => by rw [log_associated_valuation]; exact hsize i none g
      const := fun i c => ((has_independent_restrictions i).1 c).2
      scale := fun g => by
        obtain ⟨t, ht, exc_101⟩ := hwv none g
        refine ⟨t, associated_eq_of_log_eq _ ?_ ?_⟩
        · rw [← exc_101]; simp
        · rw [ht, ((has_independent_restrictions none).1 t).1]
      value := hwr
      fin := fun g => (hsum g).1
      sum := fun g => (hsum g).2
      regular := hreg
      mul_vec_projection := h_le_1616
      ap := hwa
      compat := h_loc_2985 }
  refine ⟨{ V := Unit
            finite := inferInstance
            root := ()
            S := fun _ => S0
            I := WittCoordinateLift α
            z := local_parameter x y
            c := fun _ => 0
            H := H
            is_term_eval_section := fun e => (e.2, true)
            inj := ?_
            exists_theta_mem_mul_with_smul_identity := ?_
            germ := fun e => ⟨h_loc_7995 e.2, rfl⟩
            valuation_condition_at_each_index := h_loc_4868
            two := fun _ => ⟨fun _ => none, fun _ h => absurd rfl h⟩
            conn := fun _ => Relation.ReflTransGen.refl
            integral_coordinate_specialization := h_loc_20058
            all := szp_100 }, fun i => ⟨lift_coordinate_factor x y i, witt_lift_equation i, (h_mem_1411 i).1, h_loc_6203 i, hHp i⟩⟩
  · rintro ⟨⟨⟩, d⟩ ⟨⟨⟩, d'⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    rfl
  · intro i b hb
    cases b
    · exact absurd rfl (hb rfl)
    · exact ⟨⟨(), i⟩, rfl⟩

end prime_valuation

theorem prime_valuation : prime_valuation_bound_of_cover_and_local_sections := by
  exact prime_valuation.prime_valuation_property_1

end w_arith.BaseValGeom
