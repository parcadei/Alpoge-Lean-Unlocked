import P.InvariantPairApproximation_M68678

noncomputable section

namespace w_arith.BaseValGeom

open w_arith.PolyValuations
open Classical


namespace ValuationExtensions_3

def witt_point_hom : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun a := Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    apply ofLex.injective
    ext <;> simp

def proj : Γ →*₀ Γ := WithZero.map' witt_point_hom

theorem monotone_proj_1 : Monotone proj := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      simp only [proj, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      simp only [witt_point_hom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Prod.Lex.le_iff] at h ⊢
      simp only [ofLex_toLex, le_refl, and_true]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1

def padic_unit_setoid (p : ℕ) [Fact p.Prime] : Setoid {a : PadicAlgCl p // ‖a‖ = 1} where
  r a b := ‖(a : PadicAlgCl p) - b‖ < 1
  iseqv := ⟨fun a => by simp, fun h => by rwa [norm_sub_rev], fun {a b c} h1 h2 => by
    calc ‖(a : PadicAlgCl p) - c‖ = ‖((a : PadicAlgCl p) - b) + ((b : PadicAlgCl p) - c)‖ := by ring_nf
      _ ≤ max ‖(a : PadicAlgCl p) - b‖ ‖(b : PadicAlgCl p) - c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h1 h2⟩

def prime_valuation_space (p : ℕ) [Fact p.Prime] : Type := Quotient (padic_unit_setoid p)

def rep {p : ℕ} [Fact p.Prime] (q : prime_valuation_space p) : PadicAlgCl p := (Quotient.out q).1

theorem norm_rep_eq_one {p : ℕ} [Fact p.Prime] (q : prime_valuation_space p) : ‖rep q‖ = 1 := (Quotient.out q).2

def tendsto_of_flat_valuation_transfer (p : ℕ) [Fact p.Prime] : prime_valuation_space p := Quotient.mk _ ⟨1, norm_one⟩

structure IndicatorDecomposition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (X Y Z : F) : Prop where
  sum : X + Y + Z = algebraMap (PadicAlgCl p) F α
  prod : X * Y * Z = 1
  dX : D X = X * (Z - Y)
  lift_radius : D Y = Y * (X - Z)
  gen : IntermediateField.adjoin (PadicAlgCl p) {X / Y, Z} = ⊤
  free : Transcendental (PadicAlgCl p) (X / Y)
  deg : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {X / Y}) F = 3

def bounded_correspondence_of_pairing {F : Type} [Field F] (x y : F) : Fin 3 → F := ![-y / x, -1 / x, x ^ 2 / y]

def padic_auxiliary_polynomial (p : ℕ) [Fact p.Prime] : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def padic_plane_polynomial {p : ℕ} [Fact p.Prime] (c a : PadicAlgCl p) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.C (c / a) * (MvPolynomial.C (1 + a) + MvPolynomial.X 0) ^ 2
    - MvPolynomial.C a⁻¹ * MvPolynomial.X 0 *
      (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
    + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def local_section_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AnalyticLocalSection l D z c) (b : Bool) (w : Valuation F Γ) : Prop :=
  H.Germ b w ∧ WeightedFiberEstimate p w (H.δ 0) ∧
    (∀ g, ∃ t : PadicAlgCl p, eta_100 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1

structure PadicSectionData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (X Y Z zp : F) (h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)) (h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3))
    (centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0)
    (w : Option (Option (prime_valuation_space p)) → Valuation F Γ) : Prop where
  exists_monic_annihilator_of_commute : valuation_extension_condition_12 p l
  flow : RegularDerivation D
  exi_138 : 1 < ‖α‖
  exi_200 : IndicatorDecomposition D α X Y Z
  indicator_decomposition : IndicatorDecomposition D α Z X Y
  arithmetic_index_eq_add : zp = Z / X
  scaled_auxiliary_size_bounds : h_arg_2295.toFermionicVacuumRelations.AuxiliarySizeBounds (Z / algebraMap (PadicAlgCl p) F α)
  scaled_ratio_condition : respects_degree_bound (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α)
  quotient_size_bounds : h_arg_4213.toFermionicVacuumRelations.AuxiliarySizeBounds (Y / algebraMap (PadicAlgCl p) F α)
  scaled_valuation_condition : respects_degree_bound zp (α⁻¹ ^ 3) (Y / algebraMap (PadicAlgCl p) F α)
  quotient_size_bounds_1 : ∀ q, (centralizes_rational_vector q).toFermionicVacuumRelations.AuxiliarySizeBounds (Z / algebraMap (PadicAlgCl p) F α)
  ratio_sub_rep_condition : ∀ q, respects_degree_bound (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p) (Z / algebraMap (PadicAlgCl p) F α)
  analytic_matrix_bound_of_independence : local_section_valuation h_arg_2295 true (w none)
  base_prime_condition : local_section_valuation h_arg_4213 false (w (some none))
  rational_prime_condition_1 : ∀ q, local_section_valuation (centralizes_rational_vector q) true (w (some (some q)))

def wei_121 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Option (Option (prime_valuation_space p)) → Valuation F Γ) : Valuation F Γ :=
  (w (some (some (tendsto_of_flat_valuation_transfer p)))).map proj monotone_proj_1

def local_section_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y zp : F} (h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)) (h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3))
    (centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Option (Option (prime_valuation_space p)) → F → F
  | none => h_arg_2295.δ 0
  | some none => h_arg_4213.δ 0
  | some (some q) => (centralizes_rational_vector q).δ 0

def shifted_cyclic_ratio {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (v : Fin 3 → F) :
    Fin 3 × Option (prime_valuation_space p) → F
  | (j, none) => v j / v (j + 1)
  | (j, some q) => v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)

def inverse_cube_at_none {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Fin 3 × Option (prime_valuation_space p) → PadicAlgCl p
  | (_, none) => α⁻¹ ^ 3
  | (_, some _) => 0

def local_ratio_section {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {v : Fin 3 → F} (h_arg_2295 : ∀ j : Fin 3, AnalyticLocalSection l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (centralizes_rational_vector : ∀ (j : Fin 3) (q : prime_valuation_space p), AnalyticLocalSection l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    ∀ i, AnalyticLocalSection l D (shifted_cyclic_ratio v i) (inverse_cube_at_none α i)
  | (j, none) => h_arg_2295 j
  | (j, some q) => centralizes_rational_vector j q

structure Inv_100 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (v : Fin 3 → F) (h_arg_2295 : ∀ j : Fin 3, AnalyticLocalSection l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (centralizes_rational_vector : ∀ (j : Fin 3) (q : prime_valuation_space p), AnalyticLocalSection l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Prop where
  exists_monic_annihilator_of_commute : valuation_extension_condition_12 p l
  flow : RegularDerivation D
  exi_138 : 1 < ‖α‖
  exi_200 : ∀ j, IndicatorDecomposition D α (v j) (v (j + 1)) (v (j + 2))
  scaled_auxiliary_size_bounds : ∀ j, (h_arg_2295 j).toFermionicVacuumRelations.AuxiliarySizeBounds (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  scaled_ratio_condition : ∀ j, respects_degree_bound (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  quotient_size_bounds_1 : ∀ j q, (centralizes_rational_vector j q).toFermionicVacuumRelations.AuxiliarySizeBounds (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  ratio_sub_rep_condition : ∀ j q, respects_degree_bound (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p)
    (v (j + 2) / algebraMap (PadicAlgCl p) F α)

def signed_prime_index {p : ℕ} [Fact p.Prime] (j : Fin 3) : Option (Option (prime_valuation_space p)) → (Fin 3 × Option (prime_valuation_space p)) × Bool
  | none => ((j, none), true)
  | some none => ((j + 2, none), false)
  | some (some q) => ((j, some q), true)

open Polynomial in
theorem cubic_polynomial_ne_zero {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0) :
    P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 ≠ 0 := by
  have hX2 : (X ^ 2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have h_loc_368 : (X ^ 2 + X : K[X]) ≠ 0 := by
    intro h; rw [h] at hX2; simp at hX2
  have h_loc_21546 : Q ^ 3 ≠ 0 := pow_ne_zero _ hQ
  have h3 : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 2 + 3 * Q.natDegree := by
    rw [natDegree_mul h_loc_368 h_loc_21546, hX2, natDegree_pow]
  have hCX : (C α * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree := by
    calc (C α * X * P * Q ^ 2).natDegree
        ≤ (C α * X * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ ((C α * X).natDegree + P.natDegree) + 2 * Q.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 1 + P.natDegree + 2 * Q.natDegree := by omega
  have h1 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
  intro h
  rcases lt_or_ge Q.natDegree P.natDegree with hab | hab
  · have hlt : (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_neg, h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show P ^ 3 + (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3)
      = P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 by ring, h, h1] at e
    simp at e
    omega
  · have hlt : (P ^ 3 - C α * X * P * Q ^ 2).natDegree < ((X ^ 2 + X) * Q ^ 3).natDegree := by
      refine (natDegree_sub_le _ _).trans_lt ?_
      rw [h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [h, h3, natDegree_zero] at e
    omega

open Polynomial in
theorem cubic_ne_zero_of_mem_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) {s : F}
    (hs : Transcendental K s) (r : F) (hr : r ∈ IntermediateField.adjoin K {s}) :
    r ^ 3 - algebraMap K F α * s * r + (s ^ 2 + s) ≠ 0 := by
  have key : ∀ P Q : K[X], Q ≠ 0 → (aeval s P / aeval s Q) ^ 3
      - algebraMap K F α * s * (aeval s P / aeval s Q) + (s ^ 2 + s) ≠ 0 := by
    intro P Q hQ h
    have hQs : aeval s Q ≠ 0 := fun h0 => hs ⟨Q, hQ, h0⟩
    apply hs
    refine ⟨_, cubic_polynomial_ne_zero α P Q hQ, ?_⟩
    have e : aeval s (P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3) = aeval s Q ^ 3 *
        ((aeval s P / aeval s Q) ^ 3 - algebraMap K F α * s * (aeval s P / aeval s Q)
          + (s ^ 2 + s)) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      field_simp
    rw [e, h, mul_zero]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hr
  by_cases hQ : Q = 0
  · have := key 0 1 one_ne_zero
    simpa [hQ] using this
  · exact key P Q hQ

theorem inv_satisfies_cubic {F : Type} [Field F] (α a b c : F) (hsum : a + b + c = α)
    (height_bound_prod : a * b * c = 1) : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at height_bound_prod
  have e : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = (1 - a * b * c) / b ^ 3 := by
    rw [← hsum]; field_simp; ring
  rw [e, height_bound_prod, sub_self, zero_div]

open Polynomial in
theorem exists_monic_cubic_inv {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (height_bound_prod : a * b * c = 1) :
    ∃ q : (IntermediateField.adjoin K {a / b})[X], q.Monic ∧ q.natDegree = 3 ∧ aeval b⁻¹ q = 0 ∧
      (Transcendental K (a / b) → ∀ r, ¬ q.IsRoot r) := by
  set L := IntermediateField.adjoin K {a / b}
  set g : L := IntermediateField.AdjoinSimple.gen K (a / b)
  have hg : (g : F) = a / b := rfl
  refine ⟨X ^ 3 - C (algebraMap K L α * g) * X + C (g ^ 2 + g), ?_, ?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · have := inv_satisfies_cubic _ a b c hsum height_bound_prod
    simpa [hg] using this
  · intro hs r hr
    apply cubic_ne_zero_of_mem_adjoin α hs r r.2
    have := congrArg (algebraMap L F) hr
    simpa [hg] using this

theorem finrank_adjoin_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (height_bound_prod : a * b * c = 1) (hs : Transcendental K (a / b))
    (hgen : IntermediateField.adjoin K {a / b, c} = ⊤) :
    Module.finrank (IntermediateField.adjoin K {a / b}) F = 3 := by
  set L := IntermediateField.adjoin K {a / b} with hL
  obtain ⟨q, hm, hd, hq, scaled_root_bound⟩ := exists_monic_cubic_inv α a b c hsum height_bound_prod
  have ha : a ≠ 0 := by rintro rfl; simp at height_bound_prod
  have hb : b ≠ 0 := by rintro rfl; simp at height_bound_prod
  have hirr : Irreducible q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) (scaled_root_bound hs)
  have stable_subspace_of_commuting_span := minpoly.eq_of_irreducible_of_monic hirr hq hm
  have hint : IsIntegral L b⁻¹ := ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have hsL : a / b ∈ IntermediateField.adjoin L {b⁻¹} :=
    (IntermediateField.adjoin L {b⁻¹}).algebraMap_mem
      ⟨a / b, IntermediateField.mem_adjoin_simple_self K (a / b)⟩
  have hc : c = b⁻¹ ^ 2 * (a / b)⁻¹ := by
    have hc' : c = (a * b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination height_bound_prod)
    rw [hc']; field_simp
  have extension_size_le : c ∈ IntermediateField.adjoin L {b⁻¹} := by
    rw [hc]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L _) _) (inv_mem hsL)
  have htop : IntermediateField.adjoin L {b⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K {a / b, c} := hgen ▸ trivial
    have hle : IntermediateField.adjoin K {a / b, c} ≤
        (IntermediateField.adjoin L {b⁻¹}).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact hsL
      · exact extension_size_le
    exact hle hz
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← stable_subspace_of_commuting_span, hd]

theorem algebraic_of_ratio_algebraic {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (height_bound_prod : a * b * c = 1) (hs : IsAlgebraic K (a / b)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c := by
  obtain ⟨q, hm, -, hq, -⟩ := exists_monic_cubic_inv α a b c hsum height_bound_prod
  have ha0 : a ≠ 0 := by rintro rfl; simp at height_bound_prod
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; simp at height_bound_prod
  have hint : IsIntegral (IntermediateField.adjoin K {a / b}) b⁻¹ :=
    ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a / b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  have hu : IsAlgebraic K b⁻¹ := hint.isAlgebraic.restrictScalars_of_isIntegral K
  have hs' : a / b ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hs
  have hu' : b⁻¹ ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hu
  have hb : b ∈ algebraicClosure K F := by simpa using inv_mem hu'
  have ha : a ∈ algebraicClosure K F := by
    have := mul_mem hs' hb
    rwa [div_mul_cancel₀ _ analytic_polynomial_condition_of_special_linear] at this
  have hc' : c = (a * b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination height_bound_prod)
  have hc : c ∈ algebraicClosure K F := by rw [hc']; exact inv_mem (mul_mem ha hb)
  exact ⟨mem_algebraicClosure_iff.1 ha, mem_algebraicClosure_iff.1 hb,
    mem_algebraicClosure_iff.1 hc⟩

theorem derivation_third_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (height_bound_prod : a * b * c = 1) (adjoin_bound_of_polynomial_relation : D a = a * (c - b)) (pulled_back_operator_condition : D b = b * (a - c)) :
    D c = c * (b - a) := by
  have ha : a ≠ 0 := by rintro rfl; simp at height_bound_prod
  have hb : b ≠ 0 := by rintro rfl; simp at height_bound_prod
  have h := congrArg D height_bound_prod
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, adjoin_bound_of_polynomial_relation, pulled_back_operator_condition] at h
  have e : a * b * (D c - c * (b - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 (mul_ne_zero ha hb)
  · exact sub_eq_zero.1 h0

theorem constant_sum_unit_product_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (a b c : F)
    (hsum : a + b + c = algebraMap (PadicAlgCl p) F α) (height_bound_prod : a * b * c = 1)
    (adjoin_bound_of_polynomial_relation : D a = a * (c - b)) (pulled_back_operator_condition : D b = b * (a - c))
    (hgen : IntermediateField.adjoin (PadicAlgCl p) {a / b, c} = ⊤)
    (halg : IsAlgebraic (PadicAlgCl p) a → IsAlgebraic (PadicAlgCl p) b →
      IsAlgebraic (PadicAlgCl p) c → False) : IndicatorDecomposition D α a b c :=
  have hme_109 : Transcendental (PadicAlgCl p) (a / b) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := algebraic_of_ratio_algebraic α a b c hsum height_bound_prod hs
    exact halg h1 h2 h3
  { sum := hsum, prod := height_bound_prod, dX := adjoin_bound_of_polynomial_relation, lift_radius := pulled_back_operator_condition, gen := hgen, free := hme_109,
    deg := finrank_adjoin_ratio α a b c hsum height_bound_prod hme_109 hgen }

open Polynomial in
theorem normal_coordinates_derivative {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hd : TateNormalFormCoordinates D α x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have hx : x ≠ 0 := by rintro rfl; exact hd.free isAlgebraic_zero
  have hy : y ≠ 0 := by
    intro h0
    have h := hd.eq
    rw [h0] at h
    have h3 : x ^ 3 = 0 := by linear_combination -h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
  have hf : 2 * y + algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
    intro hf
    apply hd.free
    have exists_weighted_homogeneous_monic_relation : (4 * X ^ 3 + (C α * X + 1) ^ 2 : (PadicAlgCl p)[X]).natDegree = 3 := by
      compute_degree!
    refine ⟨4 * X ^ 3 + (C α * X + 1) ^ 2, ?_, ?_⟩
    · intro h0
      rw [h0, natDegree_zero] at exists_weighted_homogeneous_monic_relation
      omega
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      linear_combination (-4) * hd.eq + (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) * hf
  refine ⟨hx, hy, ?_⟩
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  have e : (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) *
      (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hf
  · exact sub_eq_zero.1 h0

theorem cyclic_indicator_decomposition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hd : TateNormalFormCoordinates D α x y) (hα : 1 < ‖α‖) :
    ∀ j : Fin 3, IndicatorDecomposition D α (bounded_correspondence_of_pairing x y j) (bounded_correspondence_of_pairing x y (j + 1)) (bounded_correspondence_of_pairing x y (j + 2)) := by
  obtain ⟨hx, hy, hlo_117⟩ := normal_coordinates_derivative hd
  have hE : y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3 = 0 := sub_eq_zero.2 hd.eq
  have hsum : -y / x + -1 / x + x ^ 2 / y = algebraMap (PadicAlgCl p) F α := by
    have e : -y / x + -1 / x + x ^ 2 / y - algebraMap (PadicAlgCl p) F α =
        -(y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x * y) := by
      field_simp; ring
    rw [← sub_eq_zero, e, hE, neg_zero, zero_div]
  have height_bound_prod : -y / x * (-1 / x) * (x ^ 2 / y) = 1 := by field_simp
  have dX : D (-y / x) = -y / x * (x ^ 2 / y - -1 / x) := by
    have e : D (-y / x) - -y / x * (x ^ 2 / y - -1 / x) =
        2 * (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x ^ 2 := by
      rw [Derivation.leibniz_div, map_neg, hlo_117, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, mul_zero, zero_div]
  have lift_radius : D (-1 / x) = -1 / x * (-y / x - x ^ 2 / y) := by
    have e : D (-1 / x) - -1 / x * (-y / x - x ^ 2 / y) =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x ^ 2 * y) := by
      rw [Derivation.leibniz_div, map_neg, Derivation.map_one_eq_zero, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, zero_div]
  have hermitian_coordinate_derivation := derivation_third_coordinate D _ _ _ height_bound_prod dX lift_radius
  have hY : IsAlgebraic (PadicAlgCl p) (-1 / x) → False := fun h => by
    apply hd.free
    apply mem_algebraicClosure_iff.1
    rw [show x = -(-1 / x)⁻¹ by field_simp]
    exact neg_mem (inv_mem (mem_algebraicClosure_iff.2 h))
  have exists_transcendence_basis_of_valuations : IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y} = ⊤ := by
    set inverse_matrix_relations := IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y}
    have h_loc_18099 : y ∈ inverse_matrix_relations := by
      have e : -y / x / (-1 / x) = y := by field_simp
      rw [← e]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have int_109 : x ^ 2 / y ∈ inverse_matrix_relations := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ inverse_matrix_relations := by
      have e : x ^ 2 = y * (x ^ 2 / y) := by field_simp
      rw [e]; exact mul_mem h_loc_18099 int_109
    have eva_108 : x ^ 2 - algebraMap (PadicAlgCl p) F α * y ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2,
        (show (Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2 :
          Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination algebraMap (PadicAlgCl p) F α ^ 2 * hd.eq +
        (x ^ 2 + algebraMap (PadicAlgCl p) F α * y + algebraMap (PadicAlgCl p) F α +
          algebraMap (PadicAlgCl p) F α ^ 2 * x) * h
    have hxE : x ∈ inverse_matrix_relations := by
      have e : x = (y ^ 2 + y) / (x ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
        rw [eq_div_iff eva_108]; linear_combination (-1 : F) * hd.eq
      rw [e]
      exact div_mem (add_mem (pow_mem h_loc_18099 2) h_loc_18099)
        (sub_mem hx2 (mul_mem (inverse_matrix_relations.algebraMap_mem α) h_loc_18099))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_loc_18099
  have zero_free_polydisc_estimate : IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x} = ⊤ := by
    set decode_assignment := IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x}
    have hm1 : -1 / x / (x ^ 2 / y) ∈ decode_assignment := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have par_101 : -y / x ∈ decode_assignment := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ decode_assignment := by
      have e : x ^ 2 = (-y / x) / (-1 / x / (x ^ 2 / y)) := by field_simp
      rw [e]; exact div_mem par_101 hm1
    have eva_108 : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) ≠ 0 := by
      intro h
      have e : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) =
          y * (y + algebraMap (PadicAlgCl p) F α * x) / x ^ 2 := by field_simp; ring
      rw [e, div_eq_zero_iff, mul_eq_zero] at h
      rcases h with (h | h) | h
      · exact hy h
      · apply hd.free
        refine ⟨Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X,
          (show (Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X :
            Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        linear_combination (-1 : F) * hd.eq + (y + 1) * h
      · exact hx (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hxE : x ∈ decode_assignment := by
      have e : x = (x ^ 2 + -y / x) /
          ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) := by
        rw [eq_div_iff eva_108, ← sub_eq_zero]
        have e2 : x * ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) - (x ^ 2 + -y / x)
            = (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x := by
          field_simp; ring
        rw [e2, hE, zero_div]
      rw [e]
      exact div_mem (add_mem hx2 par_101)
        (sub_mem (pow_mem par_101 2) (mul_mem (decode_assignment.algebraMap_mem α) par_101))
    have h_loc_18099 : y ∈ decode_assignment := by
      have e : y = -(-y / x) * x := by field_simp
      rw [e]; exact mul_mem (neg_mem par_101) hxE
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_loc_18099
  have exists_field_endomorphism_of_stable_prime : IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x} = ⊤ := by
    set E2 := IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x}
    have hm1 : x ^ 2 / y / (-y / x) ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have par_101 : -1 / x ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hxE : x ∈ E2 := by
      have e : x = -(-1 / x)⁻¹ := by field_simp
      rw [e]; exact neg_mem (inv_mem par_101)
    have hy2 : y ^ 2 ∈ E2 := by
      have e : y ^ 2 = -x ^ 3 / (x ^ 2 / y / (-y / x)) := by field_simp
      rw [e]; exact div_mem (neg_mem (pow_mem hxE 3)) hm1
    have eva_108 : algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.C α * Polynomial.X + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simpa using h
    have h_loc_18099 : y ∈ E2 := by
      have e : y = (x ^ 3 - y ^ 2) / (algebraMap (PadicAlgCl p) F α * x + 1) := by
        rw [eq_div_iff eva_108]; linear_combination hd.eq
      rw [e]
      exact div_mem (sub_mem (pow_mem hxE 3) hy2)
        (add_mem (mul_mem (E2.algebraMap_mem α) hxE) (one_mem _))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_loc_18099
  have t0 : IndicatorDecomposition D α (-y / x) (-1 / x) (x ^ 2 / y) :=
    constant_sum_unit_product_estimate D α _ _ _ hsum height_bound_prod dX lift_radius exists_transcendence_basis_of_valuations fun _ h _ => hY h
  have t1 : IndicatorDecomposition D α (-1 / x) (x ^ 2 / y) (-y / x) :=
    constant_sum_unit_product_estimate D α _ _ _ (by linear_combination hsum) (by linear_combination height_bound_prod)
      lift_radius hermitian_coordinate_derivation zero_free_polydisc_estimate fun h _ _ => hY h
  have t2 : IndicatorDecomposition D α (x ^ 2 / y) (-y / x) (-1 / x) :=
    constant_sum_unit_product_estimate D α _ _ _ (by linear_combination hsum) (by linear_combination height_bound_prod)
      hermitian_coordinate_derivation dX exists_field_endomorphism_of_stable_prime fun _ _ h => hY h
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2

def padic_integral_subring_2 (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha
    change ‖b‖ ≤ 1 at hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem norm_mapped_coeff_le_one {p : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (Fin 3) (padic_integral_subring_2 p)) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.map (padic_integral_subring_2 p).subtype Q).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem coeff_last_eq_constant_pderiv {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    P.coeff (Finsupp.single 2 1) = MvPolynomial.constantCoeff (MvPolynomial.pderiv 2 P) := by
  have h := MvPolynomial.coeff_pderiv (i := (2 : Fin 3)) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  exact h.symm

theorem integral_plane_of_norm_gt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : IndicatorDecomposition D α X Y Z) (hα : 1 < ‖α‖) :
    IsIntegralPlanePresentation (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α) (padic_auxiliary_polynomial p) ∧
    (∀ a : PadicAlgCl p, ‖a‖ = 1 → IsIntegralPlanePresentation (X / Y - algebraMap (PadicAlgCl p) F a) 0
      (Z / algebraMap (PadicAlgCl p) F α) (padic_plane_polynomial (α⁻¹ ^ 3) a)) ∧ D (X / Y) ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, X = s * Y := by
    have hY : Y ≠ 0 := by
      rintro rfl
      have h := ht.prod
      simp at h
    exact ⟨X / Y, (div_mul_cancel₀ X hY).symm⟩
  have hY : Y ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hs : s ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hsY : s * Y / Y = s := mul_div_cancel_right₀ s hY
  have hgen := ht.gen
  have hme_109 := ht.free
  have exists_weighted_homogeneous_monic_relation := ht.deg
  rw [hsY] at hgen hme_109 exists_weighted_homogeneous_monic_relation
  rw [hsY]
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα0
  have hc : ‖α⁻¹ ^ 3‖ < 1 := by
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hα) (by norm_num)
  have key : s * Z * (algebraMap (PadicAlgCl p) F α - Z) ^ 2 = (1 + s) ^ 2 := by
    rw [← ht.sum]
    linear_combination (1 + s) ^ 2 * ht.prod
  have grading_compatibility_of_conjugation : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 * (1 + s) ^ 2 =
      s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
        (Z / algebraMap (PadicAlgCl p) F α) ^ 3) := by
    rw [← key]
    field_simp
    ring
  refine ⟨⟨hc, hme_109, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    refine Set.insert_subset_iff.mpr ⟨IntermediateField.subset_adjoin _ _ (by simp), ?_⟩
    rw [Set.singleton_subset_iff]
    have h1 : Z / algebraMap (PadicAlgCl p) F α ∈
        IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 := mul_mem h1 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α}) α)
    rwa [div_mul_cancel₀ _ hA] at h2
  · intro m
    have h : MvPolynomial.map (padic_integral_subring_2 p).subtype (MvPolynomial.X 1 *
        (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) =
        padic_auxiliary_polynomial p := by
      simp [padic_auxiliary_polynomial]
    rw [← h]
    exact norm_mapped_coeff_le_one _ m
  · show ‖MvPolynomial.constantCoeff (padic_auxiliary_polynomial p)‖ < 1
    simp [padic_auxiliary_polynomial]
  · rw [coeff_last_eq_constant_pderiv]
    simp [padic_auxiliary_polynomial]
  · have e : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 / s * (1 + s) ^ 2 =
        s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) / s := by
      rw [div_mul_eq_mul_div, grading_compatibility_of_conjugation]
    rw [mul_div_cancel_left₀ _ hs] at e
    simp only [padic_auxiliary_polynomial, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -e
  · rw [exists_weighted_homogeneous_monic_relation]
    convert Polynomial.natDegree_cubic (R := F) one_ne_zero (b := -2) (c := 1)
      (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / s * (1 + s) ^ 2)) using 2
    simp only [padic_auxiliary_polynomial, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have h_le_3730 : algebraMap (PadicAlgCl p) F a ≠ 0 := (map_ne_zero _).mpr ha0
    have hca : ‖α⁻¹ ^ 3 / a‖ < 1 := by
      rw [norm_div, ha, div_one]
      exact hc
    have h_le_8729 : ‖1 + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ha])
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, ha, inv_one]
    have hadj : IntermediateField.adjoin (PadicAlgCl p) {s - algebraMap (PadicAlgCl p) F a} =
        IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        have h := add_mem (IntermediateField.mem_adjoin_simple_self (PadicAlgCl p)
          (s - algebraMap (PadicAlgCl p) F a)) (IntermediateField.algebraMap_mem _ a)
        simpa using h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hme_109.aeval (Polynomial.X - Polynomial.C a)
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
        (by rw [Polynomial.leadingCoeff_X_sub_C]; exact Submonoid.one_mem _)
      simpa using h
    · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      have h0 : s - algebraMap (PadicAlgCl p) F a ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : Z / algebraMap (PadicAlgCl p) F α ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
      · have h2 := add_mem h0 (IntermediateField.algebraMap_mem _ a)
        simpa using h2
      · have h2 := mul_mem h1 (IntermediateField.algebraMap_mem _ α)
        rwa [div_mul_cancel₀ _ hA] at h2
    · intro m
      have h : MvPolynomial.map (padic_integral_subring_2 p).subtype
          (MvPolynomial.C ⟨α⁻¹ ^ 3 / a, hca.le⟩ *
            (MvPolynomial.C ⟨1 + a, h_le_8729⟩ + MvPolynomial.X 0) ^ 2
          - MvPolynomial.C ⟨a⁻¹, hia⟩ * MvPolynomial.X 0 *
            (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
          + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) = padic_plane_polynomial (α⁻¹ ^ 3) a := by
        simp [padic_plane_polynomial]
      rw [← h]
      exact norm_mapped_coeff_le_one _ m
    · have h : MvPolynomial.constantCoeff (padic_plane_polynomial (α⁻¹ ^ 3) a) = α⁻¹ ^ 3 / a * (1 + a) ^ 2 := by
        simp [padic_plane_polynomial]
      show ‖MvPolynomial.constantCoeff (padic_plane_polynomial (α⁻¹ ^ 3) a)‖ < 1
      rw [h, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h_le_8729)).trans_lt hca
    · rw [coeff_last_eq_constant_pderiv]
      simp [padic_plane_polynomial]
    · have hinv : algebraMap (PadicAlgCl p) F a * (algebraMap (PadicAlgCl p) F a)⁻¹ = 1 :=
        mul_inv_cancel₀ h_le_3730
      simp only [padic_plane_polynomial, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
        map_div₀, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(algebraMap (PadicAlgCl p) F a)⁻¹) * grading_compatibility_of_conjugation -
        (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) * hinv
    · rw [hadj, exists_weighted_homogeneous_monic_relation]
      have hb : 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
        rw [map_inv₀, mul_sub, inv_mul_cancel₀ h_le_3730, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero h_le_3730) hs
      convert Polynomial.natDegree_cubic (R := F) hb
        (b := -2 * (1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a)))
        (c := 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a))
        (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3 / a) *
          (algebraMap (PadicAlgCl p) F (1 + a) + (s - algebraMap (PadicAlgCl p) F a)) ^ 2))
        using 2
      simp only [padic_plane_polynomial, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro h0
    have e := ht.dX
    rw [Derivation.leibniz, ht.lift_radius, h0, smul_eq_mul, smul_eq_mul] at e
    have e2 : s * Y * (s * Y + Y - 2 * Z) = 0 := by linear_combination e
    have spe_100 : s * Y + Y - 2 * Z = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs hY)
    have finite_prime_condition_of_max_valuation_diff : (3 : F) * Z = algebraMap (PadicAlgCl p) F α := by linear_combination -spe_100 + ht.sum
    have h3 : (3 : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at finite_prime_condition_of_max_valuation_diff
      exact hA finite_prime_condition_of_max_valuation_diff.symm
    have int_109 : Z = algebraMap (PadicAlgCl p) F (α / 3) := by
      rw [map_div₀, map_ofNat, eq_div_iff h3]
      linear_combination finite_prime_condition_of_max_valuation_diff
    have htop : IntermediateField.adjoin (PadicAlgCl p) {s} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      refine Set.insert_subset_iff.mpr
        ⟨IntermediateField.mem_adjoin_simple_self _ _, Set.singleton_subset_iff.mpr ?_⟩
      rw [int_109]
      exact IntermediateField.algebraMap_mem _ _
    rw [htop, IntermediateField.finrank_top] at exists_weighted_homogeneous_monic_relation
    norm_num at exists_weighted_homogeneous_monic_relation

theorem value_eq_log_ord (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
    rfl

theorem lt_one_of_log_neg {γ : Γ} (hl : eta_100 γ < 0) : γ < 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [value_eq_log_ord γ h, WithZero.coe_lt_one, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  show toLex (eta_100 γ, -sum_109 γ) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem le_one_of_order_zero_log_nonpos {γ : Γ} (ho : sum_109 γ = 0) (hl : eta_100 γ ≤ 0) : γ ≤ 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [value_eq_log_ord γ h, WithZero.coe_le_one, ← ofAdd_zero, Multiplicative.ofAdd_le]
  show toLex (eta_100 γ, -sum_109 γ) ≤ toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases hl.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simp [ho]⟩

theorem constant_valuation_of_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : FermionicVacuumRelations D z c) (a ρ t : PadicAlgCl p) :
    (‖t‖ < 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1) ∧
      (‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1) := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    simp
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr h
  refine ⟨fun ht => lt_one_of_log_neg ?_,
    fun ht => le_one_of_order_zero_log_nonpos (H.real _ _ _) ?_⟩
  · rw [H.norm]
    exact Real.log_neg hn ht
  · rw [H.norm]
    exact Real.log_nonpos hn.le ht

theorem derivation_ratio_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : IndicatorDecomposition D α X Y Z) :
    D (X / Y) = X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) := by
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have h2 := D.leibniz (X / Y) Y
  rw [div_mul_cancel₀ X hY, smul_eq_mul, smul_eq_mul, ht.dX, ht.lift_radius] at h2
  rw [← ht.sum]
  apply mul_left_cancel₀ hY
  have e : Y * D (X / Y) = X * (Z - Y) - X / Y * (Y * (X - Z)) := by rw [h2]; ring
  rw [e]
  field_simp
  ring

theorem large_parameter_indicator {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : IndicatorDecomposition D α X Y Z) (hα : 1 < ‖α‖) :
    (∀ H : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3), H.toFermionicVacuumRelations.AuxiliarySizeBounds (Z / algebraMap (PadicAlgCl p) F α) → H.analytic_local_section_condition_1) ∧
    ∀ a : PadicAlgCl p, ‖a‖ = 1 → ∀ H : AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F a) 0,
      H.toFermionicVacuumRelations.AuxiliarySizeBounds (Z / algebraMap (PadicAlgCl p) F α) → H.analytic_local_section_condition_1 := by
  have hX : X ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have h_ne_zero_744 : algebraMap (PadicAlgCl p) F α ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
  have hds := derivation_ratio_eq ht
  have h3 : ‖(-3 : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_neg]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3
  refine ⟨fun H hf => ⟨-α, neg_ne_zero.mpr hα0, fun a ρ hadm => ?_⟩,
    fun a ha H hf => ⟨-α * a, ?_, fun b ρ hadm => ?_⟩⟩
  · have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
    have hs : X / Y ≠ 0 := div_ne_zero hX hY
    simp only [hc, ↓reduceIte]
    rw [hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        (algebraMap (PadicAlgCl p) F (-α) * (X / Y)) - 1 =
        algebraMap (PadicAlgCl p) F (-3) * (Z / algebraMap (PadicAlgCl p) F α) := by
      simp only [map_neg, map_ofNat]
      field_simp
      ring
    rw [e, map_mul]
    calc _ ≤ H.v a ρ (Z / algebraMap (PadicAlgCl p) F α) :=
          mul_le_of_le_one_left' ((constant_valuation_of_norm_lt H.toFermionicVacuumRelations a ρ (-3)).2 h3)
      _ < 1 := hf.small a ρ hadm
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have h_le_3730 : algebraMap (PadicAlgCl p) F a ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    have hκ : algebraMap (PadicAlgCl p) F (-α * a) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
    have hC := constant_valuation_of_norm_lt H.toFermionicVacuumRelations b ρ
    have h_lt_573 : D (X / Y - algebraMap (PadicAlgCl p) F a) = D (X / Y) := by
      rw [D.map_sub, D.map_algebraMap, sub_zero]
    simp only [↓reduceIte, mul_one]
    rw [h_lt_573, hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        algebraMap (PadicAlgCl p) F (-α * a) - 1 =
        algebraMap (PadicAlgCl p) F a⁻¹ * (X / Y - algebraMap (PadicAlgCl p) F a) +
          algebraMap (PadicAlgCl p) F (-3 * a⁻¹) *
            (X / Y * (Z / algebraMap (PadicAlgCl p) F α)) := by
      simp only [map_neg, map_mul, map_inv₀, map_ofNat]
      field_simp
      ring
    have hzb : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b) =
        H.v b ρ (algebraMap (PadicAlgCl p) F ρ) := by
      have hg := H.pow_dvd_of_mem_sup_span b ρ hadm Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
        map_one, map_one, map_div₀] at hg
      have hρ : H.v b ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
        exact hadm.2.1
      rwa [div_eq_one_iff_eq hρ] at hg
    have hb : ‖b‖ < 1 := by
      rcases hadm.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hz : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) < 1 := by
      have h := Valuation.map_add_lt (H.v b ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b)
        (y := algebraMap (PadicAlgCl p) F b) (by rw [hzb]; exact (hC ρ).1 hadm.2.2.1) ((hC b).1 hb)
      rwa [sub_add_cancel] at h
    have hs : H.v b ρ (X / Y) ≤ 1 := by
      have h := (Valuation.map_add (H.v b ρ) (X / Y - algebraMap (PadicAlgCl p) F a)
        (algebraMap (PadicAlgCl p) F a)).trans (max_le hz.le ((hC a).2 ha.le))
      rwa [sub_add_cancel] at h
    have hη := hf.small b ρ hadm
    have h3a : ‖(-3 * a⁻¹ : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ha, inv_one, mul_one]
      exact h3
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) :=
            mul_le_of_le_one_left' ((hC a⁻¹).2 (by rw [norm_inv, ha, inv_one]))
        _ < 1 := hz
    · rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ H.v b ρ (X / Y) * H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) :=
            mul_le_of_le_one_left' ((hC _).2 h3a)
        _ ≤ H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) := mul_le_of_le_one_left' hs
        _ < 1 := hη

theorem exists_norm_between_and_one_2 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have hlo_200 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have level_ne_one : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hlo_200 (max_lt hA one_pos)
  have form_nonneg_of_mem : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero form_nonneg_of_mem)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem local_section_germ_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (b : Bool)
    (w : Valuation F Γ) (hg : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    sum_109 (w (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  obtain ⟨hb, hG⟩ := hg
  have h_loc_1576 : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr ht
  obtain ⟨r, hr1, hr⟩ := hG _ h_loc_1576
  have key : ∀ σ : PadicAlgCl p, max r ‖c‖ < ‖σ‖ → ‖σ‖ < 1 →
      Real.log ‖t‖ = eta_100 (w (algebraMap (PadicAlgCl p) F t)) +
        sum_109 (w (algebraMap (PadicAlgCl p) F t)) * Real.log ‖σ‖ := by
    intro σ h_loc_16077 h_loc_9138
    have h_loc_986 : ‖c‖ < ‖σ‖ := lt_of_le_of_lt (le_max_right _ _) h_loc_16077
    have h_le_7128 : r < ‖σ‖ := lt_of_le_of_lt (le_max_left _ _) h_loc_16077
    have h_le_6533 : σ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h_loc_986
      linarith [norm_nonneg c]
    cases b with
    | true =>
      have hadm : SmallRangeSequence c 0 σ := ⟨Or.inr rfl, h_le_6533, h_loc_9138, by
        rw [norm_zero, max_eq_right (norm_nonneg σ)]; exact h_loc_986⟩
      have h1 := hr σ hadm (by simpa using h_le_7128)
      rw [H.norm] at h1
      simpa using h1
    | false =>
      have hc : c ≠ 0 := hb rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h_lt_439 : 0 < ‖σ‖ := norm_pos_iff.mpr h_le_6533
      have height_ratio_le : c / (c / σ) = σ := by field_simp
      have hadm : SmallRangeSequence c 0 (c / σ) := by
        refine ⟨Or.inr rfl, div_ne_zero hc h_le_6533, ?_, ?_⟩
        · rw [norm_div, div_lt_one h_lt_439]; exact h_loc_986
        · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ h_lt_439]
          nlinarith
      have h1 := hr (c / σ) hadm (by simpa [height_ratio_le] using h_le_7128)
      rw [H.norm] at h1
      simpa [height_ratio_le] using h1
  obtain ⟨σ1, h_le_8729, h1b⟩ := exists_norm_between_and_one_2 (p := p) (max r ‖c‖) (max_lt hr1 H.thin)
  obtain ⟨σ2, h_loc_13632, h2b⟩ := exists_norm_between_and_one_2 (p := p) ‖σ1‖ h1b
  have shifted_commutator_sandwich_eq_zero := key σ1 h_le_8729 h1b
  have mul_106 := key σ2 (lt_trans h_le_8729 h_loc_13632) h2b
  have h_lt_1342 : 0 < ‖σ1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right r _)) h_le_8729
  have exh_100 : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log h_lt_1342 h_loc_13632
  have ho : (sum_109 (w (algebraMap (PadicAlgCl p) F t)) : ℝ) = 0 := by
    have h3 : (sum_109 (w (algebraMap (PadicAlgCl p) F t)) : ℝ) *
        (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  have ho' : sum_109 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by exact_mod_cast ho
  refine ⟨ho', ?_⟩
  rw [ho] at shifted_commutator_sandwich_eq_zero
  linarith

theorem eq_lex_log_zero (γ : Γ) (h : γ ≠ 0) :
    proj γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, witt_point_hom, eta_100, WithZero.unzero_coe]

theorem order_proj_eq_zero (γ : Γ) : sum_109 (proj γ) = 0 := by
  by_cases h : γ = 0
  · subst h
    simp [sum_109]
  · rw [eq_lex_log_zero γ h]
    simp [sum_109, WithZero.unzero_coe]

theorem analytic_section_ratio_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)} {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w) :
    wei_121 w (p : F) < 1 ∧ (∀ g, sum_109 (wei_121 w g) = 0) ∧
    (∀ g, ∃ c : PadicAlgCl p, wei_121 w g = wei_121 w (algebraMap (PadicAlgCl p) F c)) ∧
    WeightedFiberEstimate p (wei_121 w) ((centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).δ 0) ∧ ∀ d (c : PadicAlgCl p), sum_109 (w d (algebraMap (PadicAlgCl p) F c)) = 0 := by
  have continuous_matrix_eq := h.rational_prime_condition_1 (tendsto_of_flat_valuation_transfer p)
  have hw0 : ∀ g, wei_121 w g = proj (w (some (some (tendsto_of_flat_valuation_transfer p))) g) := fun g => rfl
  have hconst : ∀ d (t : PadicAlgCl p), t ≠ 0 → sum_109 (w d (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      eta_100 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro d t ht
    rcases d with _ | _ | q
    · exact local_section_germ_estimate _ _ _ h.analytic_matrix_bound_of_independence.1 t ht
    · exact local_section_germ_estimate _ _ _ h.base_prime_condition.1 t ht
    · exact local_section_germ_estimate _ _ _ (h.rational_prime_condition_1 q).1 t ht
  have h_loc_19963 : ∀ g g', g ≠ 0 → g' ≠ 0 → eta_100 (w (some (some (tendsto_of_flat_valuation_transfer p))) g) =
      eta_100 (w (some (some (tendsto_of_flat_valuation_transfer p))) g') →
      wei_121 w g = wei_121 w g' := by
    intro g g' hg hg' he
    rw [hw0, hw0, eq_lex_log_zero _ ((Valuation.ne_zero_iff _).mpr hg),
      eq_lex_log_zero _ ((Valuation.ne_zero_iff _).mpr hg'), he]
  refine ⟨?_, fun g => order_proj_eq_zero _, ?_, ?_, ?_⟩
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h_loc_17082 : (p : F) = algebraMap (PadicAlgCl p) F (p : PadicAlgCl p) := (map_natCast _ p).symm
    have hc := (hconst (some (some (tendsto_of_flat_valuation_transfer p))) _ hp0).2
    have eva_108 : w (some (some (tendsto_of_flat_valuation_transfer p))) (algebraMap (PadicAlgCl p) F (p : PadicAlgCl p)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hp0)
    rw [h_loc_17082, hw0, eq_lex_log_zero _ eva_108,     hc]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
      have h' := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
      rw [PadicAlgCl.valuation_p] at h'
      rw [← h']
      simp
    have hlt : Real.log ‖(p : PadicAlgCl p)‖ < 0 := by
      apply Real.log_neg
      · rw [hpn]; positivity
      · rw [hpn, div_lt_one (by linarith)]; linarith
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      Prod.Lex.lt_iff]
    left
    simpa using hlt
  · intro g
    obtain ⟨t, mem_base_of_mem_dvr_localizations, height_pair_one⟩ := continuous_matrix_eq.2.2.1 g
    refine ⟨t, ?_⟩
    by_cases hg : g = 0
    · have exc_101 : t = 0 := height_pair_one.mpr hg
      simp [hg, exc_101]
    · have exc_101 : t ≠ 0 := fun h0 => hg (height_pair_one.mp h0)
      apply h_loc_19963 _ _ hg ((map_ne_zero _).mpr exc_101)
      rw [mem_base_of_mem_dvr_localizations, (hconst (some (some (tendsto_of_flat_valuation_transfer p))) t exc_101).2]
  · have hA := continuous_matrix_eq.2.1
    refine ⟨fun g g' => ?_, fun g g' => ?_, ?_⟩
    · simp only [hw0]
      calc proj (w (some (some (tendsto_of_flat_valuation_transfer p))) _)
          ≤ proj (w (some (some (tendsto_of_flat_valuation_transfer p))) (p : F) *
            max (w (some (some (tendsto_of_flat_valuation_transfer p))) g) (w (some (some (tendsto_of_flat_valuation_transfer p))) g')) :=
            monotone_proj_1 (hA.add g g')
        _ = _ := by rw [map_mul, monotone_proj_1.map_max]
    · simp only [hw0]
      calc proj (w (some (some (tendsto_of_flat_valuation_transfer p))) _)
          ≤ proj (w (some (some (tendsto_of_flat_valuation_transfer p))) (p : F) *
            (w (some (some (tendsto_of_flat_valuation_transfer p))) g * w (some (some (tendsto_of_flat_valuation_transfer p))) g')) :=
            monotone_proj_1 (hA.mul g g')
        _ = _ := by rw [map_mul, map_mul]
    · simp only [hw0]
      calc proj (w (some (some (tendsto_of_flat_valuation_transfer p))) _)
          ≤ proj (w (some (some (tendsto_of_flat_valuation_transfer p))) (p : F) * w (some (some (tendsto_of_flat_valuation_transfer p))) (p : F)) :=
            monotone_proj_1 hA.prime
        _ = _ := by rw [map_mul]
  · intro d t
    by_cases ht : t = 0
    · simp [ht, sum_109]
    · exact (hconst d t ht).1


theorem exists_lex_coordinates_of_ne_zero_1 (γ : Γ) (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ k : ℤ, γ = ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
        by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd a)).1, (ofLex (Multiplicative.toAdd a)).2, by simp⟩

theorem real_coordinate_of_pair (r : ℝ) (k : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [eta_100]

theorem order_lex_pair (r : ℝ) (k : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  simp [sum_109]

theorem real_coordinate_mul (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : eta_100 (γ * δ) = eta_100 γ + eta_100 δ := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_1 γ hγ
  obtain ⟨r', k', rfl⟩ := exists_lex_coordinates_of_ne_zero_1 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, real_coordinate_of_pair]

theorem sum_compl_coordinates_mul (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : sum_109 (γ * δ) = sum_109 γ + sum_109 δ := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_1 γ hγ
  obtain ⟨r', k', rfl⟩ := exists_lex_coordinates_of_ne_zero_1 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, order_lex_pair]
  ring

theorem log_inv_2 (γ : Γ) : eta_100 γ⁻¹ = -eta_100 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [eta_100]
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_1 γ hγ
  rw [← WithZero.coe_inv, ← ofAdd_neg, ← toLex_neg]
  simp only [Prod.neg_mk, real_coordinate_of_pair]

theorem log_pow_2 (γ : Γ) (hγ : γ ≠ 0) (n : ℕ) : eta_100 (γ ^ n) = n * eta_100 γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact real_coordinate_of_pair 0 0
  | succ n ih =>
    rw [pow_succ, real_coordinate_mul _ _ (pow_ne_zero _ hγ) hγ, ih]
    push_cast; ring

theorem lt_iff_log_lt_of_order_zero (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : sum_109 γ = 0) (h2 : sum_109 δ = 0) :
    γ < δ ↔ eta_100 γ < eta_100 δ := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_1 γ hγ
  obtain ⟨r', k', rfl⟩ := exists_lex_coordinates_of_ne_zero_1 δ hδ
  rw [order_lex_pair] at h1 h2
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk'
  rw [real_coordinate_of_pair, real_coordinate_of_pair, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt,
    toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.toLex_lt_toLex]
  simp

theorem eq_of_log_eq_ord_zero (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : sum_109 γ = 0) (h2 : sum_109 δ = 0)
    (h : eta_100 γ = eta_100 δ) : γ = δ := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_1 γ hγ
  obtain ⟨r', k', rfl⟩ := exists_lex_coordinates_of_ne_zero_1 δ hδ
  rw [order_lex_pair] at h1 h2
  rw [real_coordinate_of_pair, real_coordinate_of_pair] at h
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk' h
  rfl

theorem log_value_proj (γ : Γ) : eta_100 (proj γ) = eta_100 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [eta_100]
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_1 γ hγ
  simp [proj, witt_point_hom, eta_100]

theorem proj_order_zero (γ : Γ) : sum_109 (proj γ) = 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [sum_109]
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_1 γ hγ
  simp [proj, witt_point_hom, sum_109]

theorem ratio_multiplier_one_eq_zero : eta_100 (1 : Γ) = 0 := real_coordinate_of_pair 0 0

theorem ord_one_1 : sum_109 (1 : Γ) = 0 := by
  exact order_lex_pair 0 0

theorem lt_one_of_lex_condition (γ : Γ) (hγ : γ ≠ 0) (h : eta_100 γ < 0 ∨ (eta_100 γ = 0 ∧ 0 < sum_109 γ)) :
    γ < 1 := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_1 γ hγ
  rw [real_coordinate_of_pair, order_lex_pair] at h
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ))
      : Γ) :=
    rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem intercept_eq_of_eventually_eq (a o A B L : ℝ) (hL : L < 0) (N : ℕ)
    (h : ∀ n ≥ N, a + o * (L / (n + 1)) = A + B * (L / (n + 1))) : a = A := by
  have h1 := h N le_rfl
  have h2 := h (N + 1) (Nat.le_succ N)
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hd : L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1) ≠ 0 := by
    rw [div_sub_div _ _ (ne_of_gt hN) (by positivity)]
    apply div_ne_zero
    · have : L * ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) * L = L := by ring
      rw [this]; exact ne_of_lt hL
    · positivity
  have : (o - B) * (L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : o = B := by linarith
    subst this; linarith
  · exact absurd h0 hd

theorem local_section_branch_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AnalyticLocalSection l D z c) (b : Bool) (w : Valuation F Γ) (hG : H.Germ b w) (ρ : ℕ → PadicAlgCl p)
    (L : ℝ) (hL : L < 0) (hadm : ∀ n, SmallRangeSequence c 0 (ρ n))
    (product_index_transfer : ∀ n : ℕ, Real.log ‖if b then ρ n else c / ρ n‖ = L / (n + 1)) :
    ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, eta_100 (H.v 0 (ρ n) g) = eta_100 (w g) + sum_109 (w g) * (L / (n + 1)) := by
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  have hpos : ∀ n : ℕ, ‖(if b then ρ n else c / ρ n)‖ = Real.exp (L / (n + 1)) := by
    intro n
    have h1 := product_index_transfer n
    have eva_108 : ‖(if b then ρ n else c / ρ n)‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at h1
      have : L / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
      linarith
    rw [← h1, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm eva_108))]
  by_cases hr0 : r ≤ 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hr (ρ n) (hadm n) (by rw [hpos n]; exact lt_of_le_of_lt hr0 (Real.exp_pos _)), product_index_transfer n]
  · have hr0 : 0 < r := not_le.mp hr0
    have hlr : Real.log r < 0 := (Real.log_neg_iff hr0).mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (L / Real.log r)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have key : Real.log r < L / (n + 1) := by
      have h1 : L / Real.log r < n + 1 := by linarith
      rw [div_lt_iff_of_neg hlr] at h1
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : r < ‖(if b then ρ n else c / ρ n)‖ := by
      rw [hpos n, ← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr key
    rw [hr (ρ n) (hadm n) hlt, product_index_transfer n]

theorem log_valuation_max_bound {F : Type} [Field F] (v : Valuation F Γ) (hr : ∀ g, sum_109 (v g) = 0)
    (y u : F) (hy : y ≠ 0) (hu : u ≠ 0) (h : eta_100 (v y) ≠ eta_100 (v u)) :
    eta_100 (v (y - u)) = max (eta_100 (v y)) (eta_100 (v u)) := by
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  have hu' : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : v y < v u := (lt_iff_log_lt_of_order_zero _ _ hy' hu' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_right v this, max_eq_right h1.le]
  · have : v u < v y := (lt_iff_log_lt_of_order_zero _ _ hu' hy' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_left v this, max_eq_left h1.le]

theorem valuation_sequence_constant_limit {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hr : ∀ n g, sum_109 (v n g) = 0)
    (hk : ∀ n t, eta_100 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (y : F) (k : ℝ) (val_151 : k = 1 ∨ k = -1) (hy : ∀ n : ℕ, eta_100 (v n y) = k * (L / (n + 1)))
    (eva_108 : ∀ t, y - algebraMap (PadicAlgCl p) F t ≠ 0)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, eta_100 (v n g) = eta_100 (w g) + sum_109 (w g) * (L / (n + 1))) :
    ∀ t, eta_100 (w (y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖) := by
  intro t
  obtain ⟨N, hN⟩ := hW _ (eva_108 t)
  have hx : ∀ n : ℕ, L / ((n : ℝ) + 1) < 0 := fun n => div_neg_of_neg_of_pos hL (by positivity)
  have hy0 : y ≠ 0 := by simpa using eva_108 0
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, sub_zero, norm_zero] at hN ⊢
    rw [max_eq_left zero_le_one, Real.log_one]
    exact intercept_eq_of_eventually_eq _ _ 0 k L hL N (fun n hn => by rw [← hN n hn, hy n]; ring)
  have hsub : ∀ n : ℕ, k * (L / (n + 1)) ≠ Real.log ‖t‖ →
      eta_100 (v n (y - algebraMap (PadicAlgCl p) F t)) = max (k * (L / (n + 1))) (Real.log ‖t‖) := by
    intro n hn
    rw [log_valuation_max_bound (v n) (hr n) y _ hy0 (by simpa using ht) (by rw [hy n, hk n]; exact hn),
      hy n, hk n]
  have h_lt_269 : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rcases lt_trichotomy (Real.log ‖t‖) 0 with hb | hb | hb
  · have h1 : ‖t‖ < 1 := (Real.log_neg_iff h_lt_269).mp hb
    rw [max_eq_left h1.le, Real.log_one]
    obtain ⟨M, hM⟩ := exists_nat_gt (L / Real.log ‖t‖)
    refine intercept_eq_of_eventually_eq (eta_100 (w (y - algebraMap (PadicAlgCl p) F t))) (sum_109 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 k L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have h_le_6398 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : Real.log ‖t‖ < L / (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff_of_neg hb] at h2
      linarith
    have hkx : Real.log ‖t‖ < k * (L / (n + 1)) := by
      rcases val_151 with rfl | rfl
      · linarith
      · have := hx n; linarith
    rw [← hN n hnN, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : ‖t‖ = 1 := by
      rcases Real.log_eq_zero.mp hb with h | h | h
      · exact absurd h (ne_of_gt h_lt_269)
      · exact h
      · linarith [norm_nonneg t]
    rw [h1, max_self, Real.log_one]
    rcases val_151 with rfl | rfl
    · refine intercept_eq_of_eventually_eq (eta_100 (w (y - algebraMap (PadicAlgCl p) F t))) (sum_109 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 0 L hL N (fun n hn => ?_)
      have hkx : 1 * (L / (n + 1)) < Real.log ‖t‖ := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_lt hkx), max_eq_right hkx.le, hb]; ring
    · refine intercept_eq_of_eventually_eq (eta_100 (w (y - algebraMap (PadicAlgCl p) F t))) (sum_109 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 (-1) L hL N (fun n hn => ?_)
      have hkx : Real.log ‖t‖ < -1 * (L / (n + 1)) := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : 1 < ‖t‖ := (Real.log_pos_iff h_lt_269.le).mp hb
    rw [max_eq_right h1.le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-L / Real.log ‖t‖)
    refine intercept_eq_of_eventually_eq (eta_100 (w (y - algebraMap (PadicAlgCl p) F t))) (sum_109 (w (y -
        algebraMap (PadicAlgCl p) F t))) _ 0 L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have h_le_6398 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : -L / (n + 1) < Real.log ‖t‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : -L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff₀ hb] at h2
      linarith
    have hkx : k * (L / (n + 1)) < Real.log ‖t‖ := by
      have e1 : -L / ((n : ℝ) + 1) = -1 * (L / (n + 1)) := by ring
      rcases val_151 with rfl | rfl
      · linarith [hx n]
      · linarith
    rw [← hN n hnN, hsub n (ne_of_lt hkx), max_eq_right hkx.le]; ring

theorem log_value_variation_formula {F : Type} [Field F] (v : ℕ → Valuation F Γ) (w : Valuation F Γ)
    (L : ℝ) (hL : L < 0) (hr : ∀ n g, sum_109 (v n g) = 0) (g : F) (hg : g ≠ 0) (N : ℕ)
    (hN : ∀ n ≥ N, eta_100 (v n g) = eta_100 (w g) + sum_109 (w g) * (L / (n + 1))) (hlt : ∀ n, v n g < 1) :
    w g < 1 := by
  have hneg : ∀ n ≥ N, eta_100 (w g) + sum_109 (w g) * (L / (n + 1)) < 0 := by
    intro n hn
    rw [← hN n hn]
    have h0 : v n g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have := (lt_iff_log_lt_of_order_zero _ _ h0 one_ne_zero (hr n g) ord_one_1).mp (hlt n)
    rwa [ratio_multiplier_one_eq_zero] at this
  have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply lt_one_of_lex_condition _ hw
  rcases lt_trichotomy (eta_100 (w g)) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := hneg N le_rfl
    rw [h, zero_add] at h1
    have hx : L / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
    have : (0 : ℝ) < sum_109 (w g) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast this
  · exfalso
    obtain ⟨M, hM⟩ := exists_nat_gt (|(sum_109 (w g) : ℝ) * L| / eta_100 (w g))
    have h1 := hneg (max N M) (le_max_left _ _)
    have h_loc_12930 : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    set n : ℕ := max N M
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h2 : |(sum_109 (w g) : ℝ) * L| < eta_100 (w g) * (n + 1) := by
      rw [div_lt_iff₀ h] at hM; nlinarith
    have h3 : -|(sum_109 (w g) : ℝ) * L| ≤ (sum_109 (w g) : ℝ) * L := neg_abs_le _
    have h4 : (sum_109 (w g) : ℝ) * (L / (n + 1)) = (sum_109 (w g) : ℝ) * L / (n + 1) := by ring
    rw [h4] at h1
    have h5 : (sum_109 (w g) : ℝ) * L / (n + 1) * (n + 1) = (sum_109 (w g) : ℝ) * L := by field_simp
    nlinarith

theorem valuation_eq_of_cubic_correction {F : Type} [Field F] (v : Valuation F Γ) (η φ : F) (hη : v η < 1)
    (hlt_103 : η ≠ 0) (heq : η = φ + 2 * η ^ 2 - η ^ 3) : v η = v φ := by
  have hφ : φ = η - η ^ 2 * (2 - η) := by linear_combination (-1 : F) * heq
  have h2 : v (2 : F) ≤ 1 := by
    have : (2 : F) = 1 + 1 := by norm_num
    rw [this]
    exact le_trans (v.map_add 1 1) (by simp)
  have h_le_5635 : v (2 - η) ≤ 1 := v.map_sub_le h2 hη.le
  have height_cons_one_le_sum : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr hlt_103
  have eval2_smul_of_is_homogeneous : v (η ^ 2 * (2 - η)) < v η := by
    rw [v.map_mul, v.map_pow]
    calc v η ^ 2 * v (2 - η) ≤ v η ^ 2 * 1 := mul_le_mul' le_rfl h_le_5635
      _ = v η * v η := by rw [mul_one, sq]
      _ < 1 * v η := mul_lt_mul_of_pos_right hη (zero_lt_iff.mpr height_cons_one_le_sum)
      _ = v η := one_mul _
  rw [hφ, Valuation.map_sub_eq_of_lt_left v eval2_smul_of_is_homogeneous]

theorem section_log_value_at_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (ρ : PadicAlgCl p) (h : SmallRangeSequence c 0 ρ) : eta_100 (H.v 0 ρ z) = Real.log ‖ρ‖ := by
  have hg := H.pow_dvd_of_mem_sup_span 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_zero, sub_zero, map_one] at hg
  have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using h.2.1
  have h0 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hρ
  rw [Valuation.map_div, div_eq_one_iff_eq h0] at hg
  rw [hg, H.norm]

theorem local_parameter_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, sum_109 (v g) = 0)
    (hk : ∀ t, eta_100 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (zp η' s ζ : F) (c ρ : PadicAlgCl p) (h_lt_49 : eta_100 (v zp) = Real.log ‖ρ‖) (h_le_5827 : ‖ρ‖ < 1)
    (h_lt_505 : ρ ≠ 0) (hc : c ≠ 0) (hη : v η' < 1) (hlt_103 : η' ≠ 0)
    (heq : η' = algebraMap (PadicAlgCl p) F c / zp * (1 + zp) ^ 2 + 2 * η' ^ 2 - η' ^ 3)
    (hs : s * η' * (1 + zp) = 1 - η') (hζ : ζ * (1 + zp) = zp * (1 - η')) :
    eta_100 (v s) = Real.log ‖ρ‖ - Real.log ‖c‖ ∧ v ζ < 1 := by
  have h_lt_112 : 0 < ‖ρ‖ := norm_pos_iff.mpr h_lt_505
  have h_loc_14462 : Real.log ‖ρ‖ < 0 := Real.log_neg h_lt_112 h_le_5827
  have h_ne_zero_236 : zp ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at h_lt_49
    have : eta_100 (0 : Γ) = 0 := by simp [eta_100]
    linarith
  have h_loc_12225 : v zp ≠ 0 := (Valuation.ne_zero_iff v).mpr h_ne_zero_236
  have h_lt_69 : v zp < 1 := (lt_iff_log_lt_of_order_zero _ _ h_loc_12225 one_ne_zero (hr _)
      ord_one_1).mpr
    (by rw [h_lt_49, ratio_multiplier_one_eq_zero]; exact h_loc_14462)
  have h_loc_797 : v (1 + zp) = 1 := v.map_one_add_of_lt h_lt_69
  have h_loc_2176 : v (1 - η') = 1 := by
    rw [sub_eq_add_neg]; exact v.map_one_add_of_lt (by rwa [Valuation.map_neg])
  have scaled_root_bound := valuation_eq_of_cubic_correction v η' _ hη hlt_103 heq
  have hvc : v (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr (by simpa using
      hc)
  have h_loc_9050 : eta_100 (v η') = Real.log ‖c‖ - Real.log ‖ρ‖ := by
    rw [scaled_root_bound, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, h_loc_797, one_pow, mul_one,
      div_eq_mul_inv, real_coordinate_mul _ _ hvc (inv_ne_zero h_loc_12225), log_inv_2, hk,
          h_lt_49]
    ring
  have hs' : v s * v η' = 1 := by
    have := congrArg v hs
    rwa [Valuation.map_mul, Valuation.map_mul, h_loc_797, h_loc_2176, mul_one] at this
  have hvs : v s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs'; exact zero_ne_one hs'
  have h_ne_zero_1068 : v η' ≠ 0 := (Valuation.ne_zero_iff v).mpr hlt_103
  have hsum := congrArg eta_100 hs'
  rw [real_coordinate_mul _ _ hvs h_ne_zero_1068, ratio_multiplier_one_eq_zero, h_loc_9050] at hsum
  refine ⟨by linarith, ?_⟩
  have := congrArg v hζ
  rw [Valuation.map_mul, Valuation.map_mul, h_loc_797, h_loc_2176, mul_one, mul_one] at this
  rw [this]; exact h_lt_69

theorem valuation_sequence_limit_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hk : ∀ n t, eta_100 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, eta_100 (v n g) = eta_100 (w g) + sum_109 (w g) * (L / (n + 1))) :
    ∀ t, eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  intro t
  by_cases ht : t = 0
  · subst ht; simp [eta_100]
  obtain ⟨N, hN⟩ := hW (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
  exact intercept_eq_of_eventually_eq (eta_100 (w (algebraMap (PadicAlgCl p) F t)))
    (sum_109 (w (algebraMap (PadicAlgCl p) F t))) _ 0 L hL N (fun n hn => by rw [← hN n hn, hk]; ring)

theorem scaled_parameter_bound_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (s η : F) (c : PadicAlgCl p) (hc : c ≠ 0)
    (hC : ∀ t, eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hS : ∀ t, eta_100 (w (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (eva_108 : ∀ t, s - algebraMap (PadicAlgCl p) F t ≠ 0) (hη : w η < 1) (hlt_103 : η ≠ 0)
    (heq : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3) :
    eta_100 (w η) = Real.log ‖c‖ := by
  have scaled_root_bound := valuation_eq_of_cubic_correction w η _ hη hlt_103 heq
  have hs0 : s ≠ 0 := by simpa using eva_108 0
  have h1s : 1 + s = s - algebraMap (PadicAlgCl p) F (-1) := by simp; ring
  have h_ne_zero_1273 : 1 + s ≠ 0 := by rw [h1s]; exact eva_108 _
  have hls : eta_100 (w s) = 0 := by simpa using hS 0
  have h_loc_410 : eta_100 (w (1 + s)) = 0 := by rw [h1s, hS]; simp
  have hvc : w (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using
      hc)
  have hws : w s ≠ 0 := (Valuation.ne_zero_iff w).mpr hs0
  have h_ne_zero_783 : w (1 + s) ≠ 0 := (Valuation.ne_zero_iff w).mpr h_ne_zero_1273
  rw [scaled_root_bound, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, div_eq_mul_inv,
    real_coordinate_mul _ _ (mul_ne_zero hvc (inv_ne_zero hws)) (pow_ne_zero _ h_ne_zero_783),
    real_coordinate_mul _ _ hvc (inv_ne_zero hws), log_inv_2,
    log_pow_2 _ h_ne_zero_783, hC, hls, h_loc_410]
  ring

theorem max_one_norm_sub_unit {p : ℕ} [Fact p.Prime] (t a : PadicAlgCl p) (ha : ‖a‖ = 1) :
    max 1 ‖t - a‖ = max 1 ‖t‖ := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    calc ‖t - a‖ = ‖t + (-a)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖t‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t‖ := by rw [norm_neg, ha, max_comm]
  · apply max_le (le_max_left _ _)
    calc ‖t‖ = ‖(t - a) + a‖ := by ring_nf
      _ ≤ max ‖t - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t - a‖ := by rw [ha, max_comm]

theorem normalized_coordinate_sum_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (hY : Y ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠
        0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + Z / X) = 1 - Y / algebraMap (PadicAlgCl p) F
        α := by
  field_simp
  linear_combination hsum

theorem third_coordinate_div_sum {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠ 0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    Z / algebraMap (PadicAlgCl p) F α * (1 + Z / X) = Z / X * (1 - Y / algebraMap (PadicAlgCl p) F
        α) := by
  field_simp
  linear_combination Z * hsum


theorem log_coordinate_one : eta_100 (1 : Γ) = 0 :=
  show eta_100 ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 from
    real_coordinate_of_pair 0 0

theorem order_coordinate_one : sum_109 (1 : Γ) = 0 := by
  have h := order_lex_pair 0 0
  rw [neg_zero] at h
  exact h

theorem valuation_le_one_of_log_nonpos {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, sum_109 (ω g) = 0) (x : F) (h : eta_100 (ω x) ≤ 0) : ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hc
  rw [not_le] at hc
  have h' := (lt_iff_log_lt_of_order_zero 1 (ω x) one_ne_zero ((Valuation.ne_zero_iff ω).mpr hx)
    order_coordinate_one (hr x)).mp hc
  rw [log_coordinate_one] at h'
  linarith

theorem valuation_lt_one_of_log_neg {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, sum_109 (ω g) = 0) (x : F) (h : eta_100 (ω x) < 0) : ω x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (lt_iff_log_lt_of_order_zero (ω x) 1 ((Valuation.ne_zero_iff ω).mpr hx) one_ne_zero (hr x)
    order_coordinate_one).mpr (by rw [log_coordinate_one]; exact h)

theorem valuation_eq_of_log_eq {F : Type} [Field F] (omega_inl weight_middle_variable : Valuation F Γ)
    (hr1 : ∀ g, sum_109 (omega_inl g) = 0) (rea_104 : ∀ g, sum_109 (weight_middle_variable g) = 0) (x : F)
    (h : eta_100 (omega_inl x) = eta_100 (weight_middle_variable x)) : omega_inl x = weight_middle_variable x := by
  by_cases hx : x = 0
  · simp [hx]
  exact eq_of_log_eq_ord_zero _ _ ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hx) (hr1 x) (rea_104 x) h

theorem valuation_agreement_on_constants {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (omega_inl weight_middle_variable : Valuation F Γ)
    (hk : ∀ t, omega_inl (algebraMap (PadicAlgCl p) F t) = weight_middle_variable (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, omega_inl (s - algebraMap (PadicAlgCl p) F t) = weight_middle_variable (s - algebraMap (PadicAlgCl p) F t))
    (P : Polynomial (PadicAlgCl p)) : omega_inl (Polynomial.aeval s P) = weight_middle_variable (Polynomial.aeval s P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, hk, hs]

theorem compare_valuations_on_adjoin {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (omega_inl weight_middle_variable : Valuation F Γ)
    (hk : ∀ t, omega_inl (algebraMap (PadicAlgCl p) F t) = weight_middle_variable (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, omega_inl (s - algebraMap (PadicAlgCl p) F t) = weight_middle_variable (s - algebraMap (PadicAlgCl p) F t))
    (g : F) (hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) {s}) : omega_inl g = weight_middle_variable g := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (PadicAlgCl p) g).mp hg
  rw [Valuation.map_div, Valuation.map_div, valuation_agreement_on_constants s omega_inl weight_middle_variable hk hs r,
    valuation_agreement_on_constants s omega_inl weight_middle_variable hk hs q]

def cubic_iteration {F : Type} [Field F] (a : F) : ℕ → F
  | 0 => 0
  | n + 1 => a + 2 * cubic_iteration a n ^ 2 - cubic_iteration a n ^ 3

theorem approximation_mem_intermediate_field {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (a : F) (ha : a ∈ S) (n : ℕ) : cubic_iteration a n ∈ S := by
  induction n with
  | zero => exact zero_mem S
  | succ n ih =>
    have h2 : (2 : F) ∈ S := by
      have h := add_mem (one_mem S) (one_mem S)
      rwa [one_add_one_eq_two] at h
    exact sub_mem (add_mem ha (mul_mem h2 (pow_mem ih 2))) (pow_mem ih 3)

theorem pow_succ_le_self (θ : Γ) (h : θ ≤ 1) (k : ℕ) : θ ^ (k + 1) ≤ θ := by
  rw [pow_succ]
  calc θ ^ k * θ ≤ 1 * θ := mul_le_mul' (pow_le_one' h k) le_rfl
    _ = θ := one_mul θ

theorem valuation_pow_sub_pow_le {F : Type} [Field F] (ω : Valuation F Γ) (a b : F) (δ : Γ)
    (ha : ω a ≤ 1) (hb : ω b ≤ 1) (hab : ω (a - b) ≤ δ) (k : ℕ) : ω (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul]
      calc ω a * ω (a ^ k - b ^ k) ≤ 1 * δ := mul_le_mul' ha ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, ω.map_pow]
      calc ω b ^ k * ω (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' hb k) hab
        _ = δ := one_mul δ

theorem valuation_prod_pow_sub_le {F ι' : Type} [Field F] (ω : Valuation F Γ) (x y : ι' → F)
    (d : ι' → ℕ) (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1)
    (hxy : ∀ i, ω (x i - y i) ≤ δ) (S : Finset ι') :
    ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j ^ d j * ∏ i ∈ S, x i ^ d i - y j ^ d j * ∏ i ∈ S, y i ^ d i =
        x j ^ d j * (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) +
          (x j ^ d j - y j ^ d j) * ∏ i ∈ S, y i ^ d i := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul, ω.map_pow]
      calc ω (x j) ^ d j * ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ 1 * δ :=
          mul_le_mul' (pow_le_one' (hx j) _) ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, map_prod]
      calc ω (x j ^ d j - y j ^ d j) * ∏ i ∈ S, ω (y i ^ d i) ≤ δ * 1 :=
          mul_le_mul' (valuation_pow_sub_pow_le ω _ _ δ (hx j) (hy j) (hxy j) _)
            (Finset.prod_le_one' fun i _ => by rw [ω.map_pow]; exact pow_le_one' (hy i) _)
        _ = δ := mul_one δ

theorem valuation_mv_eval_sub_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (ω : Valuation F Γ)
    (hk : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (x y : Fin 3 → F)
    (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1) (hxy : ∀ i, ω (x i - y i) ≤ δ) :
    ω (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ δ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply ω.map_sum_le
  intro m _
  rw [← mul_sub, ω.map_mul]
  calc _ ≤ 1 * δ := mul_le_mul' (hk _ (hA m))
        (valuation_prod_pow_sub_le ω x y (fun i => m i) δ hx hy hxy _)
    _ = δ := one_mul δ

theorem mv_aeval_mem_intermediate_field {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (A : MvPolynomial (Fin 3) K) (y : Fin 3 → F)
    (hy : ∀ i, y i ∈ S) : MvPolynomial.aeval y A ∈ S := by
  induction A using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  next f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  next f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hf (hy i)

theorem approximation_error_le_pow {F : Type} [Field F] (ω : Valuation F Γ) (a η : F)
    (scaled_root_bound : η = a + 2 * η ^ 2 - η ^ 3) (hη : ω η ≤ 1) (n : ℕ) :
    ω (cubic_iteration a n) ≤ ω η ∧ ω (η - cubic_iteration a n) ≤ ω η ^ (n + 1) := by
  have h2 : ω 2 ≤ 1 := by
    have h := ω.map_add 1 1
    rwa [one_add_one_eq_two, ω.map_one, max_self] at h
  have hsq : ∀ e : F, ω e ≤ ω η → ω (2 * e ^ 2) ≤ ω η := by
    intro e he
    rw [ω.map_mul, ω.map_pow]
    calc ω 2 * ω e ^ 2 ≤ 1 * ω η ^ (1 + 1) := mul_le_mul' h2 (pow_le_pow_left' he 2)
      _ ≤ ω η := by rw [one_mul]; exact pow_succ_le_self _ hη 1
  have hcu : ∀ e : F, ω e ≤ ω η → ω (e ^ 3) ≤ ω η := by
    intro e he
    rw [ω.map_pow]
    exact (pow_le_pow_left' he 3).trans (pow_succ_le_self _ hη 2)
  have ha : ω a ≤ ω η := by
    have e : a = η - 2 * η ^ 2 + η ^ 3 := by linear_combination -scaled_root_bound
    rw [e]
    exact ω.map_add_le (ω.map_sub_le le_rfl (hsq η le_rfl)) (hcu η le_rfl)
  induction n with
  | zero =>
    simp only [cubic_iteration, map_zero, sub_zero, zero_add, pow_one]
    exact ⟨zero_le', le_rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set e := cubic_iteration a n with he
    have exists_strip_exp_power : cubic_iteration a (n + 1) = a + 2 * e ^ 2 - e ^ 3 := rfl
    rw [exists_strip_exp_power]
    refine ⟨ω.map_sub_le (ω.map_add_le ha (hsq e ih1)) (hcu e ih1), ?_⟩
    have eq : η - (a + 2 * e ^ 2 - e ^ 3) =
        (η - e) * (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) := by linear_combination scaled_root_bound
    suffices hb : ω (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) ≤ ω η by
      rw [eq, ω.map_mul, pow_succ (ω η) (n + 1)]
      exact mul_le_mul' ih2 hb
    have h_loc_8659 : ω (η * e) ≤ ω η := by
      rw [ω.map_mul]
      calc ω η * ω e ≤ 1 * ω η := mul_le_mul' hη ih1
        _ = ω η := one_mul _
    have h_le_1978 : ∀ f : F, ω f ≤ ω η → ω (f ^ 2) ≤ ω η := by
      intro f hf
      rw [ω.map_pow]
      exact (pow_le_pow_left' hf 2).trans (pow_succ_le_self _ hη 1)
    apply ω.map_sub_le
    · rw [ω.map_mul]
      calc ω 2 * ω (η + e) ≤ 1 * ω η := mul_le_mul' h2 (ω.map_add_le le_rfl ih1)
        _ = ω η := one_mul _
    · exact ω.map_add_le (ω.map_add_le (h_le_1978 η le_rfl) h_loc_8659) (h_le_1978 e ih1)

theorem eventually_pow_lt {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, sum_109 (ω g) = 0) (x z : F) (hx : eta_100 (ω x) < 0) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ω x ^ (n + 1) < ω z := by
  have h_loc_20426 : ω z ≠ 0 := (Valuation.ne_zero_iff ω).mpr hz
  by_cases hx0 : x = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hx0, ω.map_zero, zero_pow (Nat.succ_ne_zero n)]
    exact zero_lt_iff.mpr h_loc_20426
  have hxz : ω x ≠ 0 := (Valuation.ne_zero_iff ω).mpr hx0
  obtain ⟨N, hN⟩ := exists_nat_gt (eta_100 (ω z) / eta_100 (ω x))
  refine ⟨N, fun n hn => ?_⟩
  rw [← ω.map_pow, lt_iff_log_lt_of_order_zero _ _ ((Valuation.ne_zero_iff ω).mpr (pow_ne_zero _ hx0))
    h_loc_20426 (hr _) (hr _), ω.map_pow, log_pow_2 _ hxz]
  have h_le_7275 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : eta_100 (ω z) / eta_100 (ω x) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff_of_neg hx] at h1
  linarith

theorem rank_one_parameter_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (hme_109 : Transcendental (PadicAlgCl p) s) (ω : Valuation F Γ)
    (hr : ∀ g, sum_109 (ω g) = 0) (hk : ∀ t, eta_100 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, eta_100 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : eta_100 (ω η) < 0) :
    ω s = 1 ∧ (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1) ∧
      ω (algebraMap (PadicAlgCl p) F c / s) ≤ 1 ∧ ω η ≤ 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hme_109 (isAlgebraic_zero)
  have log_height_le_of_size_bound : eta_100 (ω s) = 0 := by
    have h := hs 0
    simpa using h
  have h1 : ω s = 1 := eq_of_log_eq_ord_zero _ _ ((Valuation.ne_zero_iff ω).mpr hs0) one_ne_zero
    (hr s) order_coordinate_one (by rw [log_height_le_of_size_bound, log_coordinate_one])
  have val_151 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t ht =>
    valuation_le_one_of_log_nonpos ω hr _ (by rw [hk]; exact Real.log_nonpos (norm_nonneg _) ht)
  refine ⟨h1, val_151, ?_, (valuation_lt_one_of_log_neg ω hr η he).le⟩
  rw [Valuation.map_div, h1, div_one]
  exact val_151 c hc.le

theorem transcendental_parameter_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (hme_109 : Transcendental (PadicAlgCl p) s)
    (scaled_root_bound : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (ω : Valuation F Γ)
    (hr : ∀ g, sum_109 (ω g) = 0) (hk : ∀ t, eta_100 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, eta_100 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : eta_100 (ω η) < 0) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (N : ℕ) :
    ω (MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s, η] M -
      MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s,
        cubic_iteration (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) N] M) ≤
      ω η ^ (N + 1) := by
  obtain ⟨h1, val_151, hcs, hη⟩ := rank_one_parameter_estimate hc hme_109 ω hr hk hs he
  obtain ⟨h_le_1518, h_arg_13037⟩ := approximation_error_le_pow ω _ η scaled_root_bound hη N
  apply valuation_mv_eval_sub_le ω val_151 M hM
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hη
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using h_le_1518.trans hη
  · intro i
    fin_cases i
    · simp
    · simp
    · simpa using h_arg_13037

theorem scaled_root_relation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1) (hme_109 : Transcendental (PadicAlgCl p) s)
    (scaled_root_bound : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (h_loc_3958 : respects_degree_bound s c η) (omega_inl weight_middle_variable : Valuation F Γ)
    (hr1 : ∀ g, sum_109 (omega_inl g) = 0) (val_151 : ∀ t, eta_100 (omega_inl (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs1 : ∀ t, eta_100 (omega_inl (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he1 : eta_100 (omega_inl η) < 0)
    (rea_104 : ∀ g, sum_109 (weight_middle_variable g) = 0) (valuation_condition_of_analytic_hypotheses : ∀ t, eta_100 (weight_middle_variable (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (det_eq_weight_two_minor : ∀ t, eta_100 (weight_middle_variable (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (intertwine_transformed_operator : eta_100 (weight_middle_variable η) < 0) :
    ∀ g, omega_inl g = weight_middle_variable g := by
  intro g
  by_cases hg : g = 0
  · simp [hg]
  have hk : ∀ t, omega_inl (algebraMap (PadicAlgCl p) F t) = weight_middle_variable (algebraMap (PadicAlgCl p) F t) :=
    fun t => valuation_eq_of_log_eq omega_inl weight_middle_variable hr1 rea_104 _ (by rw [val_151, valuation_condition_of_analytic_hypotheses])
  have hs : ∀ t, omega_inl (s - algebraMap (PadicAlgCl p) F t) = weight_middle_variable (s - algebraMap (PadicAlgCl p) F t) :=
    fun t => valuation_eq_of_log_eq omega_inl weight_middle_variable hr1 rea_104 _ (by rw [hs1, det_eq_weight_two_minor])
  obtain ⟨P, Q, -, hP, hQ, ⟨A, B, hA, hB, -, hAB⟩, -⟩ := h_loc_3958 g hg
  have hPs : Polynomial.aeval s P ≠ 0 := fun h => hme_109 ⟨P, hP, h⟩
  have hQs : Polynomial.aeval s Q ≠ 0 := fun h => hme_109 ⟨Q, hQ, h⟩
  have eva_108 : g * Polynomial.aeval s Q / Polynomial.aeval s P ≠ 0 :=
    div_ne_zero (mul_ne_zero hg hQs) hPs
  set x : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s, η] with hx
  have hAx : MvPolynomial.aeval x A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact eva_108 hAB
  have h_loc_11024 : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact eva_108 hAB
  have h_loc_14390 : g = MvPolynomial.aeval x A / MvPolynomial.aeval x B *
      (Polynomial.aeval s P / Polynomial.aeval s Q) := by
    rw [← hAB]
    field_simp
  have h_mem_2445 : s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    IntermediateField.mem_adjoin_simple_self _ s
  have h_mem_23 : algebraMap (PadicAlgCl p) F c / s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    div_mem (IntermediateField.algebraMap_mem _ c) h_mem_2445
  have h_lt_1192 : algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 ∈
      IntermediateField.adjoin (PadicAlgCl p) {s} :=
    mul_mem h_mem_23 (pow_mem (add_mem (one_mem _) h_mem_2445) 2)
  have key : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x M ≠ 0 → omega_inl (MvPolynomial.aeval x M) = weight_middle_variable (MvPolynomial.aeval x M) := by
    intro M hM h_le_69
    obtain ⟨exists_symplectic_action_with_shift, hN1⟩ := eventually_pow_lt omega_inl hr1 η _ he1 h_le_69
    obtain ⟨N2, hN2⟩ := eventually_pow_lt weight_middle_variable rea_104 η _ intertwine_transformed_operator h_le_69
    set y : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s,
      cubic_iteration (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) (max exists_symplectic_action_with_shift N2)] with hy
    have hyS : MvPolynomial.aeval y M ∈ IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply mv_aeval_mem_intermediate_field
      intro i
      fin_cases i
      · simpa [hy] using h_mem_2445
      · simpa [hy] using h_mem_23
      · simpa [hy] using approximation_mem_intermediate_field _ _ h_lt_1192 (max exists_symplectic_action_with_shift N2)
    have c1 := transcendental_parameter_relation hc hme_109 scaled_root_bound omega_inl hr1 val_151 hs1 he1 M hM (max exists_symplectic_action_with_shift N2)
    have c2 := transcendental_parameter_relation hc hme_109 scaled_root_bound weight_middle_variable rea_104 valuation_condition_of_analytic_hypotheses det_eq_weight_two_minor intertwine_transformed_operator M hM (max exists_symplectic_action_with_shift N2)
    have e1 : omega_inl (MvPolynomial.aeval y M) = omega_inl (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact omega_inl.map_sub_eq_of_lt_left (lt_of_le_of_lt c1 (hN1 _ (le_max_left _ _)))
    have e2 : weight_middle_variable (MvPolynomial.aeval y M) = weight_middle_variable (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact weight_middle_variable.map_sub_eq_of_lt_left (lt_of_le_of_lt c2 (hN2 _ (le_max_right _ _)))
    rw [← e1, ← e2]
    exact compare_valuations_on_adjoin s omega_inl weight_middle_variable hk hs _ hyS
  rw [h_loc_14390, map_mul, map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_div,
    Valuation.map_div, key A hA hAx, key B hB h_loc_11024, valuation_agreement_on_constants s omega_inl weight_middle_variable hk hs P,
    valuation_agreement_on_constants s omega_inl weight_middle_variable hk hs Q]

theorem local_section_ratio_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)} {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w) :
    ∀ d g, eta_100 (w d g) = eta_100 (wei_121 w g) := by
  intro d g
  have hB := integral_plane_of_norm_gt_one h.exi_200 h.exi_138
  have h_loc_19980 := integral_plane_of_norm_gt_one h.indicator_decomposition h.exi_138
  have hα0 : α ≠ 0 := by rintro rfl; have := h.exi_138; rw [norm_zero] at this; linarith
  have h_loc_24386 : X ≠ 0 := by intro h0; have := h.exi_200.prod; rw [h0] at this; simp at this
  have h_mem_1528 : Y ≠ 0 := by intro h0; have := h.exi_200.prod; rw [h0] at this; simp at this
  have h_diff : Z ≠ 0 := by intro h0; have := h.exi_200.prod; rw [h0] at this; simp at this
  have h_ne_zero_744 : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have he0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have he1 : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.exi_138
  have h_lt_18 : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr he0
  have hL : Real.log ‖α⁻¹‖ < 0 := Real.log_neg h_lt_18 he1
  choose π hπ using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (α⁻¹) (Nat.succ_pos n)
  have h_loc_10858 : ∀ n : ℕ, ‖π n‖ ^ (n + 1) = ‖α⁻¹‖ := fun n => by rw [← norm_pow, hπ n]
  have uniformizer_ne_zero_1 : ∀ n, π n ≠ 0 := fun n h0 => he0 (by rw [← hπ n, h0, zero_pow (Nat.succ_ne_zero n)])
  have h_loc_6046 : ∀ n, ‖π n‖ < 1 := fun n =>
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp (by rw [h_loc_10858 n]; exact he1)
  have h_loc_15252 : ∀ n, ‖α⁻¹‖ ≤ ‖π n‖ := fun n => by
    rw [← h_loc_10858 n]; exact pow_le_of_le_one (norm_nonneg _) (h_loc_6046 n).le (Nat.succ_ne_zero n)
  have h_loc_14855 : ∀ n : ℕ, Real.log ‖π n‖ = Real.log ‖α⁻¹‖ / (n + 1) := fun n => by
    have := congrArg Real.log (h_loc_10858 n)
    rw [Real.log_pow] at this
    rw [← this]; push_cast; field_simp
  have hc3 : ‖α⁻¹ ^ 3‖ < ‖α⁻¹‖ := by
    rw [norm_pow]
    have : ‖α⁻¹‖ ^ 3 < ‖α⁻¹‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ h_lt_18 he1 (by norm_num)
    simpa using this
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ he0
  have h_loc_9572 : ∀ n, SmallRangeSequence (α⁻¹ ^ 3) 0 (π n) := fun n =>
    ⟨Or.inr rfl, uniformizer_ne_zero_1 n, h_loc_6046 n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact lt_of_lt_of_le hc3 (h_loc_15252 n)⟩
  have h_loc_8134 : ∀ n, SmallRangeSequence (0 : PadicAlgCl p) 0 (π n) := fun n =>
    ⟨Or.inr rfl, uniformizer_ne_zero_1 n, h_loc_6046 n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.mpr (uniformizer_ne_zero_1 n)⟩
  have h_loc_390 : ∀ n, SmallRangeSequence (α⁻¹ ^ 3) 0 (α⁻¹ ^ 3 / π n) := fun n => by
    refine ⟨Or.inr rfl, div_ne_zero hc0 (uniformizer_ne_zero_1 n), ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (uniformizer_ne_zero_1 n))]; exact lt_of_lt_of_le hc3 (h_loc_15252 n)
    · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ (norm_pos_iff.mpr (uniformizer_ne_zero_1 n))]
      have := norm_pos_iff.mpr hc0
      nlinarith [h_loc_6046 n]
  have eventually_eq_chart_transition := local_section_branch_estimate h_arg_2295 true (w none) h.analytic_matrix_bound_of_independence.1 π _ hL h_loc_9572
    (fun n => by simpa using h_loc_14855 n)
  have fueter_polya_count := fun q => local_section_branch_estimate (centralizes_rational_vector q) true (w (some (some q))) (h.rational_prime_condition_1 q).1 π _ hL
    h_loc_8134 (fun n => by simpa using h_loc_14855 n)
  have stable_under_block_det := local_section_branch_estimate h_arg_4213 false (w (some none)) h.base_prime_condition.1 (fun n => α⁻¹ ^ 3 / π n) _
    hL h_loc_390 (fun n => by
      show Real.log ‖α⁻¹ ^ 3 / (α⁻¹ ^ 3 / π n)‖ = _
      rw [div_div_cancel₀ hc0]; exact h_loc_14855 n)
  have hme_109 := hB.1.free
  have eva_108 : ∀ t, X / Y - algebraMap (PadicAlgCl p) F t ≠ 0 := by
    intro t h0; apply hme_109; rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap t
  have hlt_103 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero h_diff h_ne_zero_744
  have scaled_root_bound : Z / algebraMap (PadicAlgCl p) F α = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / (X / Y) *
      (1 + X / Y) ^ 2 + 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 -
      (Z / algebraMap (PadicAlgCl p) F α) ^ 3 := by
    have := hB.1.root
    simp only [padic_auxiliary_polynomial, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [map_pow]; exact this
  have key : ∀ d, (∀ t, eta_100 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, eta_100 (w d (X / Y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖)) ∧
      w d (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    rintro (_ | _ | q)
    · refine ⟨valuation_sequence_limit_estimate (fun n => h_arg_2295.v 0 (π n)) _ _ hL (fun n t => h_arg_2295.norm 0 (π n)
        t) eventually_eq_chart_transition,
        valuation_sequence_constant_limit (fun n => h_arg_2295.v 0 (π n)) _ _ hL (fun n g => h_arg_2295.real 0 (π n) g)
          (fun n t => h_arg_2295.norm 0 (π n) t) (X / Y) 1 (Or.inl rfl)
          (fun n => by rw [one_mul]; exact (section_log_value_at_zero h_arg_2295.toFermionicVacuumRelations (π n) (h_loc_9572 n)).trans
                         (h_loc_14855 n))
          eva_108 eventually_eq_chart_transition, ?_⟩
      obtain ⟨N, hN⟩ := eventually_eq_chart_transition _ hlt_103
      exact log_value_variation_formula (fun n => h_arg_2295.v 0 (π n)) _ _ hL (fun n g => h_arg_2295.real 0 (π n) g) _
        hlt_103 N hN (fun n => h.scaled_auxiliary_size_bounds.small 0 (π n) (h_loc_9572 n))
    · have h_subset_119 := h_loc_19980.1.root
      simp only [padic_auxiliary_polynomial, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one,
          map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h_subset_119
      rw [← h.arithmetic_index_eq_add, ← map_pow] at h_subset_119
      have hY' : Y / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero h_mem_1528 h_ne_zero_744
      have hsum := h.exi_200.sum
      have hs : X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + zp) =
          1 - Y / algebraMap (PadicAlgCl p) F α := by
        rw [h.arithmetic_index_eq_add]; exact normalized_coordinate_sum_1 X Y Z α h_loc_24386 h_mem_1528 h_ne_zero_744 hsum
      have hζ : Z / algebraMap (PadicAlgCl p) F α * (1 + zp) =
          zp * (1 - Y / algebraMap (PadicAlgCl p) F α) := by
        rw [h.arithmetic_index_eq_add]; exact third_coordinate_div_sum X Y Z α h_loc_24386 h_ne_zero_744 hsum
      have combine_arithmetic_bounds := fun n : ℕ => local_parameter_valuation (h_arg_4213.v 0 (α⁻¹ ^ 3 / π n)) (h_arg_4213.real 0 _)
        (h_arg_4213.norm 0 _) zp _ (X / Y) (Z / algebraMap (PadicAlgCl p) F α) (α⁻¹ ^ 3) (α⁻¹ ^ 3 / π n)
        (section_log_value_at_zero h_arg_4213.toFermionicVacuumRelations _ (h_loc_390 n)) (h_loc_390 n).2.2.1 (h_loc_390 n).2.1 hc0
        (h.quotient_size_bounds.small 0 _ (h_loc_390 n)) hY' h_subset_119 hs hζ
      have hy : ∀ n : ℕ, eta_100 (h_arg_4213.v 0 (α⁻¹ ^ 3 / π n) (X / Y)) = -1 * (Real.log ‖α⁻¹‖ / (n + 1))
          := by
        intro n
        rw [(combine_arithmetic_bounds n).1, norm_div, Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr (uniformizer_ne_zero_1
            n)),
          h_loc_14855]
        ring
      refine ⟨valuation_sequence_limit_estimate (fun n => h_arg_4213.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL
        (fun n t => h_arg_4213.norm 0 _ t) stable_under_block_det,
        valuation_sequence_constant_limit (fun n => h_arg_4213.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => h_arg_4213.real 0 _
            g)
          (fun n t => h_arg_4213.norm 0 _ t) (X / Y) (-1) (Or.inr rfl) hy eva_108 stable_under_block_det, ?_⟩
      obtain ⟨N, hN⟩ := stable_under_block_det _ hlt_103
      exact log_value_variation_formula (fun n => h_arg_4213.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => h_arg_4213.real
          0 _ g) _
        hlt_103 N hN (fun n => (combine_arithmetic_bounds n).2)
    · have hy : ∀ n : ℕ, eta_100 ((centralizes_rational_vector q).v 0 (π n) (X / Y - algebraMap (PadicAlgCl p) F (rep q))) =
          1 * (Real.log ‖α⁻¹‖ / (n + 1)) := fun n => by
        rw [one_mul]; exact (section_log_value_at_zero (centralizes_rational_vector q).toFermionicVacuumRelations (π n) (h_loc_8134 n)).trans (h_loc_14855 n)
      have hne' : ∀ t, X / Y - algebraMap (PadicAlgCl p) F (rep q) - algebraMap (PadicAlgCl p) F t
          ≠ 0 := by
        intro t; rw [sub_sub, ← map_add]; exact eva_108 _
      have hS := valuation_sequence_constant_limit (fun n => (centralizes_rational_vector q).v 0 (π n)) _ _ hL
        (fun n g => (centralizes_rational_vector q).real 0 (π n) g) (fun n t => (centralizes_rational_vector q).norm 0 (π n) t) _ 1 (Or.inl rfl) hy
            hne' (fueter_polya_count q)
      refine ⟨valuation_sequence_limit_estimate (fun n => (centralizes_rational_vector q).v 0 (π n)) _ _ hL (fun n t => (centralizes_rational_vector q).norm 0 (π
          n) t)
        (fueter_polya_count q), fun t => ?_, ?_⟩
      · have e1 : X / Y - algebraMap (PadicAlgCl p) F t = X / Y - algebraMap (PadicAlgCl p) F (rep
          q) -
            algebraMap (PadicAlgCl p) F (t - rep q) := by rw [map_sub]; ring
        rw [e1, hS, max_one_norm_sub_unit _ _ (norm_rep_eq_one q)]
      · obtain ⟨N, hN⟩ := fueter_polya_count q _ hlt_103
        exact log_value_variation_formula (fun n => (centralizes_rational_vector q).v 0 (π n)) _ _ hL (fun n g => (centralizes_rational_vector q).real 0 (π
            n) g) _
          hlt_103 N hN (fun n => (h.quotient_size_bounds_1 q).small 0 (π n) (h_loc_8134 n))
  have hc : ‖α⁻¹ ^ 3‖ < 1 := lt_trans hc3 he1
  have nice : ∀ d, (∀ g, sum_109 ((w d).map proj monotone_proj_1 g) = 0) ∧
      (∀ t, eta_100 ((w d).map proj monotone_proj_1 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, eta_100 ((w d).map proj monotone_proj_1 (X / Y - algebraMap (PadicAlgCl p) F t)) =
        Real.log (max 1 ‖t‖)) ∧
      eta_100 ((w d).map proj monotone_proj_1 (Z / algebraMap (PadicAlgCl p) F α)) < 0 := by
    intro d
    obtain ⟨hC, hS, hE⟩ := key d
    refine ⟨fun g => by rw [Valuation.map_apply]; exact proj_order_zero _,
      fun t => by rw [Valuation.map_apply, log_value_proj]; exact hC t,
      fun t => by rw [Valuation.map_apply, log_value_proj]; exact hS t, ?_⟩
    rw [Valuation.map_apply, log_value_proj,
      scaled_parameter_bound_1 (w d) _ _ _ hc0 hC hS eva_108 hE hlt_103 scaled_root_bound]
    exact Real.log_neg (norm_pos_iff.mpr hc0) hc
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := nice d
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := nice (some (some (tendsto_of_flat_valuation_transfer p)))
  have e := congrArg eta_100 (scaled_root_relation_bound hc hme_109 scaled_root_bound h.scaled_ratio_condition _ _ a1 a2 a3 le_one_sub_inv_mul evr_100 blm_100 def_100 par_102 g)
  rw [Valuation.map_apply, Valuation.map_apply, log_value_proj, log_value_proj] at e
  rw [show wei_121 w g = proj (w (some (some (tendsto_of_flat_valuation_transfer p))) g) from rfl, log_value_proj]
  exact e

def real_value_group_element (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem log_section_eq (r : ℝ) : eta_100 (real_value_group_element r) = r := by
  simp [eta_100, real_value_group_element]

theorem real_group_element_ne_zero (r : ℝ) : real_value_group_element r ≠ 0 := WithZero.coe_ne_zero

theorem eq_real_embedding_of_order_zero {a : Γ} (ha : a ≠ 0) (h : sum_109 a = 0) :
    a = real_value_group_element (eta_100 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp only [sum_109, eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h ⊢
  unfold real_value_group_element
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simp
  · simp [h]

theorem real_value_le_iff_2 {r s : ℝ} : real_value_group_element r ≤ real_value_group_element s ↔ r ≤ s := by
  unfold real_value_group_element
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.le_iff, ofLex_toLex, le_refl, and_true]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem value_embed_lt_iff {r s : ℝ} : real_value_group_element r < real_value_group_element s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, real_value_le_iff_2]

theorem value_of_zero_eq_one : real_value_group_element 0 = 1 := rfl

theorem proj_eq_of_ne_zero {a : Γ} (ha : a ≠ 0) : proj a = real_value_group_element (eta_100 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp [proj, witt_point_hom, eta_100, real_value_group_element]

theorem log_value_proj_1 (a : Γ) : eta_100 (proj a) = eta_100 a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [proj_eq_of_ne_zero ha, log_section_eq]

theorem sum_compl_coordinates_proj (a : Γ) : sum_109 (proj a) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [sum_109]
  · rw [proj_eq_of_ne_zero ha]; simp [sum_109, real_value_group_element]

theorem exists_padic_norm_between_2 (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have hpn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max r 0 ^ n < ‖(p : PadicAlgCl p)‖ :=
    exists_pow_lt_of_lt_one hp0 (max_lt hr one_pos)
  have form_nonneg_of_mem : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p))
    (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero form_nonneg_of_mem)]; exact_mod_cast form_nonneg_of_mem)
  have h_loc_24594 : ρ ^ n = p := by simpa [sub_eq_zero] using hρ
  have hnorm : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, h_loc_24594]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow form_nonneg_of_mem] at h_loc_24594
    exact hpn h_loc_24594.symm
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := n) h
    linarith
  · by_contra h
    push Not at h
    have : ‖ρ‖ ^ n ≤ max r 0 ^ n := pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left _ _)) n
    linarith

theorem small_range_at_origin {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    SmallRangeSequence (0 : PadicAlgCl p) 0 ρ := by
  refine ⟨Or.inr rfl, h0, h1, ?_⟩
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_pos_iff.2 h0

theorem log_value_of_algebra_map {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (finite_criterion_of_specialization : ∀ g, sum_109 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, eta_100 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = real_value_group_element (Real.log ‖t‖) := by
  rw [← hlg t]
  exact eq_real_embedding_of_order_zero ((Valuation.ne_zero_iff u).2 ((map_ne_zero _).2 ht)) (finite_criterion_of_specialization _)

theorem padic_norm_valuation_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (finite_criterion_of_specialization : ∀ g, sum_109 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, eta_100 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) :
    u (algebraMap (PadicAlgCl p) F s) ≤ u (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.1 h)
  rw [log_value_of_algebra_map finite_criterion_of_specialization hlg hs, log_value_of_algebra_map finite_criterion_of_specialization hlg ht, real_value_le_iff_2]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem analytic_germ_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AnalyticLocalSection l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (hB : ∀ ρ, SmallRangeSequence (0 : PadicAlgCl p) 0 ρ → eta_100 (H.v 0 ρ g) ≤ B) : eta_100 (W g) ≤ B := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (sum_109 (W g) : ℝ)
  set ε : ℝ := (eta_100 (W g) - B) / (|k| + 1) with h_arg_9815
  have val_151 : 0 < |k| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) val_151
  obtain ⟨ρ, h_lt_505, h_le_5827, hρr⟩ := exists_padic_norm_between_2 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : SmallRangeSequence (0 : PadicAlgCl p) 0 ρ := small_range_at_origin h_lt_505 h_le_5827
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h_lt_505) h_le_5827
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h_lt_505)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : -(|k| * ε) ≤ k * Real.log ‖ρ‖ := by
    rcases abs_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k| * ε < eta_100 (W g) - B := by
    rw [h_arg_9815, mul_div_assoc', div_lt_iff₀ val_151]
    nlinarith [abs_nonneg k]
  linarith

theorem germ_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AnalyticLocalSection l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (N : ℕ) (hB : ∀ ρ, SmallRangeSequence (0 : PadicAlgCl p) 0 ρ → B + N * Real.log ‖ρ‖ ≤ eta_100 (H.v 0 ρ g)) :
    B ≤ eta_100 (W g) := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (sum_109 (W g) : ℝ)
  set ε : ℝ := (B - eta_100 (W g)) / (|k - N| + 1) with h_arg_9815
  have val_151 : 0 < |k - N| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) val_151
  obtain ⟨ρ, h_lt_505, h_le_5827, hρr⟩ := exists_padic_norm_between_2 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : SmallRangeSequence (0 : PadicAlgCl p) 0 ρ := small_range_at_origin h_lt_505 h_le_5827
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h_lt_505) h_le_5827
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h_lt_505)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : k * Real.log ‖ρ‖ - N * Real.log ‖ρ‖ ≤ |k - N| * ε := by
    rcases abs_cases (k - N) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k - N| * ε < B - eta_100 (W g) := by
    rw [h_arg_9815, mul_div_assoc', div_lt_iff₀ val_151]
    nlinarith [abs_nonneg (k - N)]
  linarith

theorem germ_constant_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AnalyticLocalSection l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hc : ∀ t : PadicAlgCl p, sum_109 (W (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p) :
    eta_100 (W (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  by_cases ht : t = 0
  · subst ht; simp [eta_100]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).2 ht
  obtain ⟨r, hr1, hr⟩ := hG.2 _ hg
  obtain ⟨ρ, h_lt_505, h_le_5827, hρr⟩ := exists_padic_norm_between_2 p r hr1
  have he := hr ρ (small_range_at_origin h_lt_505 h_le_5827) (by simpa using hρr)
  rw [hc t, H.norm 0 ρ t] at he
  simpa using he.symm

theorem germ_transcendental_parameter {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AnalyticLocalSection l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hz : Transcendental (PadicAlgCl p) z) (P : Polynomial (PadicAlgCl p)) (n1 : ℕ)
    (hn1 : n1 ∈ P.support) (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) :
    eta_100 (W (Polynomial.aeval z P)) = Real.log ‖P.coeff n1‖ := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hn1
  have eva_108 : Polynomial.aeval z P ≠ 0 := fun h0 => hz ⟨P, hP, h0⟩
  have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
  have bounded_specialize_integer_variables : ∀ ρ, SmallRangeSequence (0 : PadicAlgCl p) 0 ρ →
      H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    intro ρ hρ
    have h1 := H.pow_dvd_of_mem_sup_span 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have h_loc_17569 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hρ.2.1)
    rw [map_div₀, div_eq_one_iff_eq h_loc_17569] at h1
    exact h1
  apply le_antisymm
  · apply analytic_germ_estimate hG eva_108
    intro ρ hρ
    have finite_criterion_of_specialization := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have h_le_6314 : H.v 0 ρ z ≤ 1 := by
      rw [bounded_specialize_integer_variables ρ hρ, ← map_one (H.v 0 ρ), ← map_one (algebraMap (PadicAlgCl p) F)]
      exact padic_norm_valuation_comparison finite_criterion_of_specialization hlg (by rw [norm_one]; exact hρ.2.2.1.le)
    have hle : H.v 0 ρ (Polynomial.aeval z P) ≤ H.v 0 ρ (algebraMap _ F (P.coeff n1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Valuation.map_sum_le
      intro n _
      rw [Algebra.smul_def, map_mul, map_pow]
      refine (mul_le_of_le_one_right' (pow_le_one' h_le_6314 n)).trans ?_
      by_cases hn : n ∈ P.support
      · exact padic_norm_valuation_comparison finite_criterion_of_specialization hlg (hmax n hn)
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
        exact zero_le
    rw [eq_real_embedding_of_order_zero ((Valuation.ne_zero_iff _).2 eva_108) (finite_criterion_of_specialization _),
      log_value_of_algebra_map finite_criterion_of_specialization hlg hc1, real_value_le_iff_2] at hle
    exact hle
  · apply germ_valuation_bound hG eva_108 n1
    intro ρ hρ
    have finite_criterion_of_specialization := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have h_lt_505 : ρ ≠ 0 := hρ.2.1
    have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (map_ne_zero _).2 h_lt_505
    have hcomp : Polynomial.aeval z P = Polynomial.aeval
        ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (P.comp (Polynomial.C ρ * Polynomial.X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero, sub_zero]
      rw [mul_div_cancel₀ _ hι]
    have hg := H.pow_dvd_of_mem_sup_span 0 ρ hρ (P.comp (Polynomial.C ρ * Polynomial.X))
    rw [← hcomp] at hg
    have h_loc_16179 : (P.comp (Polynomial.C ρ * Polynomial.X)).coeff n1 = P.coeff n1 * ρ ^ n1 :=
      Polynomial.comp_C_mul_X_coeff
    have hmem : n1 ∈ (P.comp (Polynomial.C ρ * Polynomial.X)).support := by
      rw [Polynomial.mem_support_iff, h_loc_16179]
      exact mul_ne_zero hc1 (pow_ne_zero _ h_lt_505)
    have hle := Finset.le_sup (f := fun n =>
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ((P.comp (Polynomial.C ρ * Polynomial.X)).coeff n))) hmem
    rw [← hg] at hle
    simp only [h_loc_16179] at hle
    rw [eq_real_embedding_of_order_zero ((Valuation.ne_zero_iff _).2 eva_108) (finite_criterion_of_specialization (Polynomial.aeval z P)),
      log_value_of_algebra_map finite_criterion_of_specialization hlg (mul_ne_zero hc1 (pow_ne_zero _ h_lt_505)),
      real_value_le_iff_2] at hle
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hc1)
      (pow_ne_zero _ (norm_ne_zero_iff.2 h_lt_505)), Real.log_pow] at hle
    exact hle

theorem germ_parameter_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AnalyticLocalSection l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {η : F} (hη : η ≠ 0)
    {c : PadicAlgCl p} (hc : c ≠ 0)
    (h : ∀ ρ, SmallRangeSequence (0 : PadicAlgCl p) 0 ρ → H.v 0 ρ η ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F c)) :
    eta_100 (W η) ≤ Real.log ‖c‖ := by
  apply analytic_germ_estimate hG hη
  intro ρ hρ
  have h1 := h ρ hρ
  rw [log_value_of_algebra_map (H.real 0 ρ) (H.norm 0 ρ) hc,
    eq_real_embedding_of_order_zero ((Valuation.ne_zero_iff _).2 hη) (H.real 0 ρ η),
    real_value_le_iff_2] at h1
  exact h1

theorem weighted_estimate_of_projection {p : ℕ} {F : Type} [Field F] {u w' : Valuation F Γ} {δ : F → F}
    (hu : WeightedFiberEstimate p u δ) (h : ∀ g, proj (u g) = w' g) : WeightedFiberEstimate p w' δ := by
  refine ⟨fun g k => ?_, fun g k => ?_, ?_⟩
  · simp only [← h]
    rw [← monotone_proj_1.map_max, ← map_mul]
    exact monotone_proj_1 (hu.add g k)
  · simp only [← h]
    rw [← map_mul, ← map_mul]
    exact monotone_proj_1 (hu.mul g k)
  · simp only [← h]
    rw [← map_mul]
    exact monotone_proj_1 hu.prime

theorem valuation_local_coordinates {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (finite_criterion_of_specialization : ∀ g, sum_109 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, eta_100 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {z η : F} (h_ne_zero_105 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      u (Polynomial.aeval z P) = real_value_group_element (Real.log ‖P.coeff n1‖))
    (hz : u z ≤ 1) (hη : u η < 1) : ∀ g ∈ exists_column_choice_for_det_product z (0 : PadicAlgCl p) η, u g ≤ 1 := by
  rintro g ⟨A, B, hA, hB, hB0, rfl⟩
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro t ht
    rw [← map_one u, ← map_one (algebraMap (PadicAlgCl p) F)]
    exact padic_norm_valuation_comparison finite_criterion_of_specialization hlg (by rwa [norm_one])
  have he : ∀ m : Fin 3 →₀ ℕ,
      ∏ i, (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) i ^ m i =
        z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, zero_div]
  have lie_bracket_eq_zero_of_ne : ∀ m : Fin 3 →₀ ℕ, ∏ i, (![z, 0, 0] : Fin 3 → F) i ^ m i =
      z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have h0 : u ((0 : F) ^ 0) ≤ 1 ∧ ∀ k : ℕ, u ((0 : F) ^ k) ≤ 1 := by
    refine ⟨by simp, fun k => ?_⟩
    rw [map_pow]
    exact pow_le_one' (by rw [map_zero]; exact zero_le) k
  have hA1 : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) ≤ 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro m _
    rw [he, map_mul, map_mul, map_mul]
    exact mul_le_one' (hc1 _ (hA m))
      (mul_le_one' (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _))
        (by rw [map_pow]; exact pow_le_one' hη.le _))
  set B' : Polynomial (PadicAlgCl p) :=
    MvPolynomial.aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) B with hB'
  have h_mem_1702 : Polynomial.aeval z B' = MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B := by
    rw [hB', MvPolynomial.comp_aeval_apply]
    have hf : (fun i => Polynomial.aeval z
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = ![z, 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have h_le_288 : B'.coeff 0 = B.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hB',
      MvPolynomial.comp_aeval_apply]
    have h_loc_19828 : (fun i => Polynomial.aeval (0 : PadicAlgCl p)
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = 0 := by
      funext i
      fin_cases i <;> simp
    rw [h_loc_19828, MvPolynomial.aeval_zero]
    rfl
  have h_mem_2540 : 0 ∈ B'.support := by
    rw [Polynomial.mem_support_iff, h_le_288]
    exact norm_ne_zero_iff.1 (by rw [hB0]; exact one_ne_zero)
  have h_loc_12466 : 1 ≤ u (MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by
    rw [← h_mem_1702]
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image B'.support (fun n => ‖B'.coeff n‖) ⟨0, h_mem_2540⟩
    rw [h_ne_zero_105 B' n1 hn1 hmax, ← value_of_zero_eq_one, real_value_le_iff_2]
    apply Real.log_nonneg
    have := hmax 0 h_mem_2540
    rw [h_le_288, hB0] at this
    exact this
  have hdiff : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
      MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m _
    rw [← mul_sub, he, lie_bracket_eq_zero_of_ne]
    have hfac : z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 - z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 =
        z ^ m 0 * (0 : F) ^ m 1 * (η ^ m 2 - (0 : F) ^ m 2) := by ring
    rw [hfac, map_mul, map_mul, map_mul]
    have hlast : u (η ^ m 2 - (0 : F) ^ m 2) < 1 := by
      by_cases hm : m 2 = 0
      · rw [hm, pow_zero, pow_zero, sub_self, map_zero]
        exact zero_lt_one
      · rw [zero_pow hm, sub_zero, map_pow]
        exact pow_lt_one' hη hm
    have h_loc_19404 : u (z ^ m 0) * u ((0 : F) ^ m 1) ≤ 1 :=
      mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _)
    have combine_arithmetic_bounds : u (z ^ m 0) * u ((0 : F) ^ m 1) * u (η ^ m 2 - (0 : F) ^ m 2) < 1 :=
      (mul_le_mul' h_loc_19404 le_rfl).trans_lt (by rw [one_mul]; exact hlast)
    exact (mul_le_mul' (hc1 _ (hB m)) le_rfl).trans_lt (by rw [one_mul]; exact combine_arithmetic_bounds)
  have hBe : 1 ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) := by
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B =
        MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B +
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
            MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hdiff.trans_le h_loc_12466)]
    exact h_loc_12466
  have h_exists_12 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B ≠ 0 := by
    intro h_loc_23187
    rw [h_loc_23187, map_zero] at hBe
    exact absurd hBe (not_le.2 zero_lt_one)
  calc u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B)
      ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) *
          u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) :=
        le_mul_of_one_le_right' hBe
    _ = u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) := by
        rw [← map_mul, div_mul_cancel₀ _ h_exists_12]
    _ ≤ 1 := hA1


theorem ratio_section_coordinates {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)} {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w) (hU : weighted_fiber_derivation_approximation) :
    ∀ d, ∃ φ : F, ∀ g, wei_121 w (local_section_construction h_arg_2295 h_arg_4213 centralizes_rational_vector d g - (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).δ 0 g - φ * D g) ≤
      wei_121 w (p : F) * wei_121 w g := by
  intro d
  have hBt := integral_plane_of_norm_gt_one h.exi_200 h.exi_138
  have h_mem_1411 := hBt.2.1 (rep (tendsto_of_flat_valuation_transfer p)) (norm_rep_eq_one _)
  have hDz : D (X / Y - algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hBt.2.2
  have h_loc_9608 := analytic_section_ratio_estimate h
  have hE := local_section_ratio_condition h
  have hG := (h.rational_prime_condition_1 (tendsto_of_flat_valuation_transfer p)).1
  have h_ne_zero_699 : ∀ g, wei_121 w g = proj (w (some (some (tendsto_of_flat_valuation_transfer p))) g) := fun g => rfl
  have finite_criterion_of_specialization : ∀ g, sum_109 (wei_121 w g) = 0 := h_loc_9608.2.1
  have h_loc_2916 := germ_constant_valuation hG (h_loc_9608.2.2.2.2 _)
  have hlg : ∀ t : PadicAlgCl p, eta_100 (wei_121 w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro t
    rw [h_ne_zero_699, log_value_proj_1, h_loc_2916]
  have hz := h_mem_1411.free
  have h_loc_18451 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      wei_121 w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) P) =
        real_value_group_element (Real.log ‖P.coeff n1‖) := by
    intro P n1 hn1 hmax
    have hP : P ≠ 0 := by
      rintro rfl
      simp at hn1
    have eva_108 : Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) P ≠ 0 :=
      fun h0 => hz ⟨P, hP, h0⟩
    rw [eq_real_embedding_of_order_zero ((Valuation.ne_zero_iff _).2 eva_108) (finite_criterion_of_specialization _), h_ne_zero_699, log_value_proj_1,
      germ_transcendental_parameter hG hz P n1 hn1 hmax]
  have h_loc_17349 : ∀ P : Polynomial (PadicAlgCl p),
      wei_121 w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) P) =
        P.support.sup fun n => wei_121 w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
    intro P
    by_cases hP : P = 0
    · subst hP
      simp only [map_zero, Polynomial.support_zero, Finset.sup_empty]
      exact le_antisymm zero_le bot_le
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖)
      (Polynomial.support_nonempty.2 hP)
    rw [h_loc_18451 P n1 hn1 hmax]
    have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
    apply le_antisymm
    · rw [← log_value_of_algebra_map finite_criterion_of_specialization hlg hc1]
      exact Finset.le_sup (f := fun n => wei_121 w (algebraMap (PadicAlgCl p) F (P.coeff n))) hn1
    · apply Finset.sup_le
      intro n hn
      rw [← log_value_of_algebra_map finite_criterion_of_specialization hlg hc1]
      exact padic_norm_valuation_comparison finite_criterion_of_specialization hlg (hmax n hn)
  have coordinate_height_bound_one : wei_121 w (X / Y - algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) ≤ 1 := by
    have h1 := h_loc_18451 Polynomial.X 1 (by rw [Polynomial.support_X]; exact Finset.mem_singleton_self 1)
      (by
        intro n hn
        rw [Polynomial.support_X, Finset.mem_singleton] at hn
        rw [hn])
    rw [Polynomial.aeval_X, Polynomial.coeff_X_one, norm_one, Real.log_one,
      value_of_zero_eq_one] at h1
    exact h1.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.exi_138
    rw [norm_zero] at this
    linarith
  have h_loc_14057 := h.exi_200.prod
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at h_loc_14057
  have int_109 : Z ≠ 0 := by
    rintro rfl
    simp at h_loc_14057
  have h_ne_zero_744 : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).2 hα0
  have hlt_103 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero int_109 h_ne_zero_744
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have hlo_102 : X / Y * (Z / algebraMap (PadicAlgCl p) F α) *
      (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
    have hs := h.exi_200.sum
    have hX : X ≠ 0 := by
      rintro rfl
      simp at h_loc_14057
    have hZ' : Z = (X * Y)⁻¹ := eq_inv_of_mul_eq_one_right h_loc_14057
    have h1 : 1 - Z / algebraMap (PadicAlgCl p) F α = (X + Y) / algebraMap (PadicAlgCl p) F α := by
      rw [eq_div_iff h_ne_zero_744, sub_mul, div_mul_cancel₀ _ h_ne_zero_744, one_mul]
      linear_combination -hs
    have h2 : 1 + X / Y = (X + Y) / Y := by
      rw [one_add_div hY, add_comm]
    rw [h1, h2, hZ', map_pow, map_inv₀]
    field_simp
  have wed_100 : ∀ ρ, SmallRangeSequence (0 : PadicAlgCl p) 0 ρ →
      (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) ≤
        (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) := by
    intro ρ hρ
    have h_loc_7076 := (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).real 0 ρ
    have h_le_2981 := (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).norm 0 ρ
    have h_lt_505 : ρ ≠ 0 := hρ.2.1
    have h1 := (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).pow_dvd_of_mem_sup_span 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have h_loc_17569 : (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_lt_505)
    rw [map_div₀, div_eq_one_iff_eq h_loc_17569] at h1
    have h_le_1280 : (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (X / Y - algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) < 1 := by
      rw [h1, log_value_of_algebra_map h_loc_7076 h_le_2981 h_lt_505, ← value_of_zero_eq_one, value_embed_lt_iff]
      exact Real.log_neg (norm_pos_iff.2 h_lt_505) hρ.2.2.1
    have ha0 : rep (tendsto_of_flat_valuation_transfer p) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_rep_eq_one]; exact one_ne_zero)
    have harnack_imaginary_part : (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) = 1 := by
      rw [log_value_of_algebra_map h_loc_7076 h_le_2981 ha0, norm_rep_eq_one, Real.log_one, value_of_zero_eq_one]
    have hs : (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (X / Y) = 1 := by
      have h3 := Valuation.map_add_eq_of_lt_right ((centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p)))
        (y := algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) (by rw [harnack_imaginary_part]; exact h_le_1280)
      rw [sub_add_cancel, harnack_imaginary_part] at h3
      exact h3
    have h_mem_78 : (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) < 1 :=
      (h.quotient_size_bounds_1 (tendsto_of_flat_valuation_transfer p)).small 0 ρ hρ
    have h_loc_2176 : (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (1 - Z / algebraMap (PadicAlgCl p) F α) = 1 :=
      Valuation.map_one_sub_of_lt _ h_mem_78
    have h1s : (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ (1 + X / Y) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_one]) hs.le)
    have hk := congrArg (⇑((centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).v 0 ρ)) hlo_102
    rw [map_mul, map_mul, map_pow, hs, h_loc_2176, one_pow, one_mul, mul_one, map_mul, map_pow] at hk
    rw [hk]
    refine (mul_le_of_le_one_right' ?_).trans (le_of_eq ?_)
    · rw [map_pow]
      exact pow_le_one' h1s 2
    · rw [map_pow (algebraMap (PadicAlgCl p) F)]
  have h_lt_140 : wei_121 w (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    have eval2_smul_of_is_homogeneous := germ_parameter_estimate hG hlt_103 hc0 wed_100
    rw [eq_real_embedding_of_order_zero ((Valuation.ne_zero_iff _).2 hlt_103) (finite_criterion_of_specialization _), h_ne_zero_699, log_value_proj_1,
      ← value_of_zero_eq_one, value_embed_lt_iff]
    refine eval2_smul_of_is_homogeneous.trans_lt ?_
    apply Real.log_neg (norm_pos_iff.2 hc0)
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h.exi_138) (by norm_num)
  have h_loc_10773 : ∀ d' g, proj (w d' g) = wei_121 w g := by
    intro d' g
    by_cases hg : g = 0
    · subst hg
      simp
    rw [proj_eq_of_ne_zero ((Valuation.ne_zero_iff _).2 hg), hE d' g,
      ← eq_real_embedding_of_order_zero ((Valuation.ne_zero_iff _).2 hg) (finite_criterion_of_specialization g)]
  have h_loc_8594 : WeightedFiberEstimate p (wei_121 w) (local_section_construction h_arg_2295 h_arg_4213 centralizes_rational_vector d) := by
    rcases d with _ | _ | q
    · exact weighted_estimate_of_projection h.analytic_matrix_bound_of_independence.2.1 (h_loc_10773 none)
    · exact weighted_estimate_of_projection h.base_prime_condition.2.1 (h_loc_10773 (some none))
    · exact weighted_estimate_of_projection (h.rational_prime_condition_1 q).2.1 (h_loc_10773 (some (some q)))
  have h_loc_19329 : ∀ t : PadicAlgCl p, (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).δ 0 (algebraMap (PadicAlgCl p) F t) =
      local_section_construction h_arg_2295 h_arg_4213 centralizes_rational_vector d (algebraMap (PadicAlgCl p) F t) := by
    intro t
    rcases d with _ | _ | q
    · exact ((centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).algebraic_relation_of_cofinite_specializations 0 t).trans (h_arg_2295.algebraic_relation_of_cofinite_specializations 0 t).symm
    · exact ((centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).algebraic_relation_of_cofinite_specializations 0 t).trans (h_arg_4213.algebraic_relation_of_cofinite_specializations 0 t).symm
    · exact ((centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).algebraic_relation_of_cofinite_specializations 0 t).trans ((centralizes_rational_vector q).algebraic_relation_of_cofinite_specializations 0 t).symm
  exact hU p F D _ _ _ (wei_121 w) ((centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).δ 0) (local_section_construction h_arg_2295 h_arg_4213 centralizes_rational_vector d) h_mem_1411 (h.ratio_sub_rep_condition (tendsto_of_flat_valuation_transfer p)) hDz
    finite_criterion_of_specialization hlg h_loc_17349 (valuation_local_coordinates finite_criterion_of_specialization hlg h_loc_18451 coordinate_height_bound_one h_lt_140) h_loc_9608.2.2.2.1 h_loc_8594 h_loc_19329

theorem log_value_mono_on_nonzero (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (extend_integer_vector : sum_109 a = 0)
    (permuted_coordinate_valuation_gap : sum_109 b = 0) : a ≤ b ↔ eta_100 a ≤ eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [sum_109, eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at extend_integer_vector permuted_coordinate_valuation_gap ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [extend_integer_vector, permuted_coordinate_valuation_gap]⟩

theorem log_lt_of_value_lt (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (extend_integer_vector : sum_109 a = 0)
    (permuted_coordinate_valuation_gap : sum_109 b = 0) : a < b ↔ eta_100 a < eta_100 b := by
  rw [← not_le, ← not_le, log_value_mono_on_nonzero b a hb ha permuted_coordinate_valuation_gap extend_integer_vector]

theorem log_order_one : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  constructor <;> simp [eta_100, sum_109, ← WithZero.coe_one, WithZero.unzero_coe]

theorem proj_components (γ : Γ) (h : γ ≠ 0) :
    eta_100 (proj γ) = eta_100 γ ∧ sum_109 (proj γ) = 0 ∧ proj γ ≠ 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, witt_point_hom, eta_100, sum_109, WithZero.unzero_coe]

theorem exists_padic_norm_gt_lt_one {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have hlo_200 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have level_ne_one : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hlo_200 (max_lt hA one_pos)
  have form_nonneg_of_mem : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero form_nonneg_of_mem)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem germ_at_zero_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AnalyticLocalSection l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : PadicAlgCl p, SmallRangeSequence 0 0 σ ∧ |eta_100 (H.v 0 σ f) - eta_100 (w f)| < ε := by
  obtain ⟨r, hr1, hr⟩ := hw.2 f hf
  set m : ℝ := (sum_109 (w f) : ℝ) with hm
  have hδ : 0 < ε / (|m| + 1) := by positivity
  obtain ⟨σ, h_loc_16077, h_loc_9138⟩ := exists_padic_norm_gt_lt_one (p := p) (max r (Real.exp (-(ε / (|m| + 1)))))
    (max_lt hr1 (by
      have h5 := Real.exp_lt_exp.mpr (show -(ε / (|m| + 1)) < 0 by linarith)
      simpa using h5))
  have h_lt_439 : 0 < ‖σ‖ :=
    lt_of_le_of_lt (Real.exp_pos _).le (lt_of_le_of_lt (le_max_right _ _) h_loc_16077)
  have h_le_6533 : σ ≠ 0 := norm_pos_iff.mp h_lt_439
  have hadm : SmallRangeSequence (0 : PadicAlgCl p) 0 σ := ⟨Or.inr rfl, h_le_6533, h_loc_9138, by simpa using h_lt_439⟩
  refine ⟨σ, hadm, ?_⟩
  have h1 := hr σ hadm (by simpa using lt_of_le_of_lt (le_max_left _ _) h_loc_16077)
  simp only [↓reduceIte] at h1
  rw [h1]
  have hle_124 : Real.log ‖σ‖ < 0 := Real.log_neg h_lt_439 h_loc_9138
  have h_loc_12726 : -(ε / (|m| + 1)) < Real.log ‖σ‖ := by
    rw [Real.lt_log_iff_exp_lt h_lt_439]
    exact lt_of_le_of_lt (le_max_right _ _) h_loc_16077
  have key : |m * Real.log ‖σ‖| < ε := by
    rw [abs_mul, abs_of_neg hle_124]
    have h2 : |m| * -Real.log ‖σ‖ ≤ |m| * (ε / (|m| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h3 : |m| * (ε / (|m| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m]
    linarith
  have h4 : eta_100 (w f) + m * Real.log ‖σ‖ - eta_100 (w f) = m * Real.log ‖σ‖ := by ring
  rw [h4]
  exact key

theorem germ_valuation_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AnalyticLocalSection l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, SmallRangeSequence 0 0 σ → eta_100 (H.v 0 σ f) ≤ L) : eta_100 (w f) ≤ L := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := germ_at_zero_estimate H w hw f hf (eta_100 (w f) - L) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.1]

theorem germ_function_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AnalyticLocalSection l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, SmallRangeSequence 0 0 σ → L ≤ eta_100 (H.v 0 σ f)) : L ≤ eta_100 (w f) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := germ_at_zero_estimate H w hw f hf (L - eta_100 (w f)) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.2]

theorem compare_one_iff_log_sign (γ : Γ) (h0 : γ ≠ 0) (ho : sum_109 γ = 0) :
    (γ ≤ 1 ↔ eta_100 γ ≤ 0) ∧ (γ < 1 ↔ eta_100 γ < 0) ∧ (1 ≤ γ ↔ 0 ≤ eta_100 γ) := by
  obtain ⟨l1, def_101⟩ := log_order_one
  refine ⟨?_, ?_, ?_⟩
  · rw [log_value_mono_on_nonzero γ 1 h0 one_ne_zero ho def_101, l1]
  · rw [log_lt_of_value_lt γ 1 h0 one_ne_zero ho def_101, l1]
  · rw [log_value_mono_on_nonzero 1 γ one_ne_zero h0 def_101 ho, l1]

theorem section_value_at_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AnalyticLocalSection l D z 0) (σ : PadicAlgCl p)
    (hσ : SmallRangeSequence 0 0 σ) : H.v 0 σ z < 1 := by
  have hg := H.pow_dvd_of_mem_sup_span 0 σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one] at hg
  have h_le_6533 : algebraMap (PadicAlgCl p) F σ ≠ 0 := (map_ne_zero _).mpr hσ.2.1
  have height_cons_one_le_sum : H.v 0 σ (algebraMap (PadicAlgCl p) F σ) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_le_6533
  rw [map_div₀, div_eq_one_iff_eq height_cons_one_le_sum] at hg
  rw [hg, (compare_one_iff_log_sign _ height_cons_one_le_sum (H.real 0 σ _)).2.1, H.norm]
  exact Real.log_neg (norm_pos_iff.mpr hσ.2.1) hσ.2.2.1

theorem valuation_monomial_le_of_factor {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hf : ∀ i, V (f i) ≤ 1) (j : Fin 3) (hj : V (f j) ≤ B) (m : Fin 3 →₀ ℕ) (hm : m j ≠ 0) :
    V (∏ i, f i ^ m i) ≤ B := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  calc V (f j ^ m j) * ∏ i ∈ Finset.univ.erase j, V (f i ^ m i) ≤ V (f j) * 1 := by
        apply mul_le_mul'
        · rw [map_pow, hk, pow_succ]
          calc V (f j) ^ k * V (f j) ≤ 1 * V (f j) :=
                mul_le_mul' (pow_le_one' (hf j) k) le_rfl
            _ = V (f j) := one_mul _
        · apply Finset.prod_le_one
          intro i _
          rw [map_pow]
          exact pow_le_one' (hf i) _
    _ = V (f j) := mul_one _
    _ ≤ B := hj

theorem monomial_sub_origin_le {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hB : B ≤ 1) (hf : ∀ i, V (f i) ≤ B) (m : Fin 3 →₀ ℕ) :
    V (∏ i, f i ^ m i - ∏ i, (fun _ => (0 : F)) i ^ m i) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hm (Finsupp.ext hc)
    have h0 : ∏ i, (fun _ => (0 : F)) i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [h0, sub_zero]
    exact valuation_monomial_le_of_factor V f B (fun i => (hf i).trans hB) j (hf j) m hj

theorem monomial_sub_axis_le {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (hx : V x ≤ 1)
    (hy : V y ≤ 1) (m : Fin 3 →₀ ℕ) :
    V (∏ i, ![x, 0, y] i ^ m i - ∏ i, ![x, 0, 0] i ^ m i) ≤ V y := by
  by_cases hm : m 2 = 0
  · have h1 : ∏ i, ![x, 0, y] i ^ m i = ∏ i, ![x, 0, (0 : F)] i ^ m i := by
      simp [Fin.prod_univ_three, hm]
    rw [h1, sub_self, map_zero]
    exact zero_le
  · have h0 : ∏ i, ![x, 0, (0 : F)] i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hm])
    rw [h0, sub_zero]
    refine valuation_monomial_le_of_factor V _ _ ?_ 2 (by simp) m hm
    intro i
    fin_cases i <;> simp [hx, hy]

theorem valuation_aeval_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (V : Valuation F Γ)
    (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (f f' : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (B : Γ) (hB : ∀ m : Fin 3 →₀ ℕ, V (∏ i, f i ^ m i - ∏ i, f' i ^ m i) ≤ B) :
    V (MvPolynomial.aeval f M - MvPolynomial.aeval f' M) ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * B := mul_le_mul' (hc _ (hM m)) (hB m)
    _ = B := one_mul B

theorem normalized_third_coordinate_identity {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y Z : F} (ht : IndicatorDecomposition D α X Y Z) (hα : α ≠ 0) :
    Z / algebraMap (PadicAlgCl p) F α * (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 * (X / Y) =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα
  have hp := ht.prod
  have hs := ht.sum
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hp
  rw [map_pow, map_inv₀]
  set A := algebraMap (PadicAlgCl p) F α
  have h1 : 1 - Z / A = (X + Y) / A := by
    field_simp
    linear_combination -hs
  rw [h1]
  field_simp
  linear_combination (X + Y) ^ 2 * hp

theorem ratio_section_identity {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)} {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w) :
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      wei_121 w (g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P - 1) < 1 := by
  intro g hg
  have harnack_imaginary_part : ‖rep (tendsto_of_flat_valuation_transfer p)‖ = 1 := norm_rep_eq_one _
  have hme_109 : Transcendental (PadicAlgCl p) (X / Y - algebraMap (PadicAlgCl p) F (rep (tendsto_of_flat_valuation_transfer p))) :=
    ((integral_plane_of_norm_gt_one h.exi_200 h.exi_138).2.1 _ harnack_imaginary_part).free
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.exi_138
    simp at this
    linarith
  have he := normalized_third_coordinate_identity h.exi_200 hα0
  have h_loc_9050 := fun σ (hσ : SmallRangeSequence 0 0 σ) => (h.quotient_size_bounds_1 (tendsto_of_flat_valuation_transfer p)).small 0 σ hσ
  have hG : (centralizes_rational_vector (tendsto_of_flat_valuation_transfer p)).Germ true (w (some (some (tendsto_of_flat_valuation_transfer p)))) := (h.rational_prime_condition_1 (tendsto_of_flat_valuation_transfer p)).1
  have h_loc_3958 := h.ratio_sub_rep_condition (tendsto_of_flat_valuation_transfer p) g hg
  have hXY : X / Y ≠ 0 := by
    have hp := h.exi_200.prod
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> simp [h0] at hp
  set a : PadicAlgCl p := rep (tendsto_of_flat_valuation_transfer p) with ha
  set map_zeta_ratio_inv_action := X / Y - algebraMap (PadicAlgCl p) F a with coordinate_height_bound_one
  set η := Z / algebraMap (PadicAlgCl p) F α with hη
  set H := centralizes_rational_vector (tendsto_of_flat_valuation_transfer p) with hH
  set tez_100 := w (some (some (tendsto_of_flat_valuation_transfer p))) with hw1
  have hW : ∀ f, wei_121 w f = proj (tez_100 f) := fun f => rfl
  have h_iff_2 : ∀ f, f ≠ 0 → (wei_121 w f ≤ 1 ↔ eta_100 (tez_100 f) ≤ 0) ∧ (wei_121 w f < 1 ↔ eta_100 (tez_100 f) < 0) ∧
      (1 ≤ wei_121 w f ↔ 0 ≤ eta_100 (tez_100 f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := proj_components _ ((Valuation.ne_zero_iff _).mpr hf)
    rw [hW, ← h1]
    exact compare_one_iff_log_sign _ h3 h2
  have h_iff_44 : ∀ σ f, f ≠ 0 → (H.v 0 σ f ≤ 1 ↔ eta_100 (H.v 0 σ f) ≤ 0) ∧
      (H.v 0 σ f < 1 ↔ eta_100 (H.v 0 σ f) < 0) ∧ (1 ≤ H.v 0 σ f ↔ 0 ≤ eta_100 (H.v 0 σ f)) :=
    fun σ f hf => compare_one_iff_log_sign _ ((Valuation.ne_zero_iff _).mpr hf) (H.real 0 σ f)
  have hle : ∀ f, (∀ σ, SmallRangeSequence 0 0 σ → H.v 0 σ f ≤ 1) → wei_121 w f ≤ 1 := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0]
    rw [(h_iff_2 f h0).1]
    exact germ_valuation_estimate H tez_100 hG f h0 0 (fun σ hσ => ((h_iff_44 σ f h0).1).mp (hf σ hσ))
  have has_independent_restrictions : ∀ f, f ≠ 0 → (∀ σ, SmallRangeSequence 0 0 σ → 1 ≤ H.v 0 σ f) → 1 ≤ wei_121 w f := by
    intro f h0 hf
    rw [(h_iff_2 f h0).2.2]
    exact germ_function_comparison H tez_100 hG f h0 0 (fun σ hσ => ((h_iff_44 σ f h0).2.2).mp (hf σ hσ))
  have hlt : ∀ f, f ≠ 0 → wei_121 w f < 1 → ∃ σ, SmallRangeSequence 0 0 σ ∧ H.v 0 σ f < 1 := by
    intro f h0 hf
    rw [(h_iff_2 f h0).2.1] at hf
    obtain ⟨σ, hσ, h1⟩ := germ_at_zero_estimate H tez_100 hG f h0 (-(eta_100 (tez_100 f))) (by linarith)
    refine ⟨σ, hσ, (h_iff_44 σ f h0).2.1.mpr ?_⟩
    rw [abs_lt] at h1
    linarith [h1.2]
  have hvc : ∀ σ, SmallRangeSequence 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro σ hσ t ht
    by_cases t0 : t = 0
    · simp [t0]
    rw [(h_iff_44 σ _ ((map_ne_zero _).mpr t0)).1, H.norm]
    exact Real.log_nonpos (norm_nonneg t) ht
  have h_loc_15351 : ∀ σ, SmallRangeSequence 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ = 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro σ hσ t ht
    have t0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    apply le_antisymm (hvc σ hσ t ht.le)
    rw [(h_iff_44 σ _ ((map_ne_zero _).mpr t0)).2.2, H.norm, ht, Real.log_one]
  have h_cont_42 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → wei_121 w (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => hle _ (fun σ hσ => hvc σ hσ t ht)
  have h_loc_16274 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → wei_121 w (algebraMap (PadicAlgCl p) F t) < 1 := by
    intro t ht
    by_cases t0 : t = 0
    · simp [t0]
    have ne : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr t0
    rw [(h_iff_2 _ ne).2.1]
    have h1 := germ_valuation_estimate H tez_100 hG _ ne (Real.log ‖t‖) (fun σ hσ => by rw [H.norm])
    linarith [Real.log_neg (norm_pos_iff.mpr t0) ht]
  have h_loc_12225 : ∀ σ, SmallRangeSequence 0 0 σ → H.v 0 σ map_zeta_ratio_inv_action < 1 := section_value_at_zero H
  have h_loc_23649 : wei_121 w map_zeta_ratio_inv_action ≤ 1 := hle _ (fun σ hσ => (h_loc_12225 σ hσ).le)
  have h_le_7015 : wei_121 w η ≤ 1 := hle _ (fun σ hσ => (h_loc_9050 σ hσ).le)
  have hvs : ∀ σ, SmallRangeSequence 0 0 σ → H.v 0 σ (X / Y) = 1 := by
    intro σ hσ
    have e : X / Y = map_zeta_ratio_inv_action + algebraMap (PadicAlgCl p) F a := by rw [coordinate_height_bound_one]; ring
    rw [congrArg (fun x => H.v 0 σ x) e,
      Valuation.map_add_eq_of_lt_right _ (by rw [h_loc_15351 σ hσ a harnack_imaginary_part]; exact h_loc_12225 σ hσ),
      h_loc_15351 σ hσ a harnack_imaginary_part]
  have hWs : wei_121 w (X / Y) = 1 :=
    le_antisymm (hle _ (fun σ hσ => (hvs σ hσ).le)) (has_independent_restrictions _ hXY (fun σ hσ => (hvs σ hσ).ge))
  obtain ⟨h_loc_2974, h_loc_16077, h_loc_9138⟩ := exists_padic_norm_gt_lt_one (p := p) 0 one_pos
  have h_le_6533 : SmallRangeSequence (0 : PadicAlgCl p) 0 h_loc_2974 :=
    ⟨Or.inr rfl, norm_pos_iff.mp h_loc_16077, h_loc_9138, by simpa using h_loc_16077⟩
  have h_lt_663 : wei_121 w η < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have h_le_3447 : wei_121 w η = 1 := le_antisymm h_le_7015 hc
    have hc3 : ‖α⁻¹ ^ 3‖ < 1 := by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h.exi_138) (by norm_num)
    have h1 : wei_121 w (1 - η) < 1 := by
      have h2 : wei_121 w (1 - η) ^ 2 = wei_121 w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) *
          wei_121 w (1 + X / Y) ^ 2 := by
        have h5 := congrArg (wei_121 w) he
        simpa only [map_mul, map_pow, h_le_3447, hWs, one_mul, mul_one] using h5
      have hr : wei_121 w (1 - η) ^ 2 < 1 := by
        rw [h2]
        calc _ ≤ wei_121 w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' (le_trans (Valuation.map_add _ _ _)
                (max_le (by simp) hWs.le)) 2)
          _ < 1 := by rw [mul_one]; exact h_loc_16274 _ hc3
      by_contra h3
      rw [not_lt] at h3
      exact absurd hr (not_lt.mpr (one_le_pow_of_one_le' h3 2))
    have eva_108 : 1 - η ≠ 0 := by
      intro h0
      have h4 := h_loc_9050 h_loc_2974 h_le_6533
      rw [show η = 1 by linear_combination -h0, map_one] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hσ, h2⟩ := hlt _ eva_108 h1
    have h3 : H.v 0 σ 1 < 1 := by
      calc H.v 0 σ 1 = H.v 0 σ (η + (1 - η)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (h_loc_9050 σ hσ) h2
    rw [map_one] at h3
    exact lt_irrefl _ h3

  have hfv : (![map_zeta_ratio_inv_action, algebraMap (PadicAlgCl p) F 0 / map_zeta_ratio_inv_action, η] : Fin 3 → F) = ![map_zeta_ratio_inv_action, 0, η] := by
    simp
  have h_loc_17574 : ∀ V : Valuation F Γ,
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1) →
      V map_zeta_ratio_inv_action ≤ 1 → V η ≤ 1 → ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      V (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) ≤
        max (V map_zeta_ratio_inv_action) (V η) := by
    intro V hc hz complex_coordinates M hM
    have h1 := valuation_aeval_comparison V hc ![map_zeta_ratio_inv_action, 0, η] (fun _ => 0) M hM (max (V map_zeta_ratio_inv_action) (V η))
      (monomial_sub_origin_le V _ _ (max_le hz complex_coordinates) (by intro i; fin_cases i <;> simp))
    rwa [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq] at h1
  have h_loc_11484 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      ‖M.coeff 0‖ = 1 → wei_121 w (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] M) = 1 := by
    intro M hM h0
    have wed_100 : ∀ σ, SmallRangeSequence 0 0 σ → H.v 0 σ (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] M) = 1 := by
      intro σ hσ
      have h1 := h_loc_17574 (H.v 0 σ) (hvc σ hσ) (h_loc_12225 σ hσ).le (h_loc_9050 σ hσ).le M hM
      rw [← h_loc_15351 σ hσ _ h0]
      apply Valuation.map_eq_of_sub_lt
      rw [h_loc_15351 σ hσ _ h0]
      exact lt_of_le_of_lt h1 (max_lt (h_loc_12225 σ hσ) (h_loc_9050 σ hσ))
    have eva_108 : MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] M ≠ 0 := by
      intro h_loc_23187
      have h2 := wed_100 h_loc_2974 h_le_6533
      rw [h_loc_23187, map_zero] at h2
      exact zero_ne_one h2
    exact le_antisymm (hle _ (fun σ hσ => (wed_100 σ hσ).le)) (has_independent_restrictions _ eva_108 (fun σ hσ => (wed_100 σ hσ).ge))
  have h_le_4664 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      wei_121 w (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] M) ≤ 1 := by
    intro M hM
    have h1 := h_loc_17574 (wei_121 w) h_cont_42 h_loc_23649 h_le_7015 M hM
    calc wei_121 w (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] M)
        = wei_121 w ((MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) +
          algebraMap (PadicAlgCl p) F (M.coeff 0)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (h1.trans (max_le h_loc_23649 h_le_7015)) (h_cont_42 _ (hM 0))
  have h_loc_977 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      wei_121 w (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] M - MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, 0] M) ≤ wei_121 w η :=
    fun M hM => valuation_aeval_comparison (wei_121 w) h_cont_42 _ _ M hM _ (monomial_sub_axis_le (wei_121 w) map_zeta_ratio_inv_action η h_loc_23649 h_le_7015)
  have exists_mvpolynomial_of_bivariate : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), Polynomial.aeval (X / Y)
      (MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] M) =
        MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, 0] M := by
    intro M
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval ![Polynomial.X - Polynomial.C a, 0, 0]
      (Polynomial.aeval (R := PadicAlgCl p) (X / Y))) M
    rw [AlgHom.comp_apply] at h1
    have wed_100 : (fun i => Polynomial.aeval (X / Y)
        ((![Polynomial.X - Polynomial.C a, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) =
        ![map_zeta_ratio_inv_action, 0, 0] := by
      funext i
      fin_cases i <;> simp [coordinate_height_bound_one]
    rw [h1, wed_100]
  have hcomp : ∀ R : Polynomial (PadicAlgCl p),
      Polynomial.aeval (X / Y) (R.comp (Polynomial.X - Polynomial.C a)) =
        Polynomial.aeval map_zeta_ratio_inv_action R := by
    intro R
    rw [Polynomial.aeval_comp]
    simp [coordinate_height_bound_one]
  obtain ⟨P, Q, -, hP0, h_ne_zero_368, hu, hu'⟩ := h_loc_3958
  unfold exists_column_choice_for_det_product at hu hu'
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hu
  obtain ⟨A', B', hA', hB', h_ne_155, hu'⟩ := hu'
  rw [hfv] at hu hu'
  have hPz : Polynomial.aeval map_zeta_ratio_inv_action P ≠ 0 := fun h0 => hme_109 ⟨P, hP0, h0⟩
  have hQz : Polynomial.aeval map_zeta_ratio_inv_action Q ≠ 0 := fun h0 => hme_109 ⟨Q, h_ne_zero_368, h0⟩
  have h_loc_4403 := h_loc_11484 B hB hB0
  have h_loc_22545 := h_loc_11484 B' hB' h_ne_155
  have h_ne_zero_971 : MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_loc_4403
    exact zero_ne_one h_loc_4403
  have h_le_4685 : wei_121 w (g * Polynomial.aeval map_zeta_ratio_inv_action Q / Polynomial.aeval map_zeta_ratio_inv_action P) = 1 := by
    have h1 : wei_121 w (g * Polynomial.aeval map_zeta_ratio_inv_action Q / Polynomial.aeval map_zeta_ratio_inv_action P) ≤ 1 := by
      rw [hu, map_div₀, h_loc_4403, div_one]
      exact h_le_4664 A hA
    have h2 : wei_121 w (Polynomial.aeval map_zeta_ratio_inv_action P / (g * Polynomial.aeval map_zeta_ratio_inv_action Q)) ≤ 1 := by
      rw [hu', map_div₀, h_loc_22545, div_one]
      exact h_le_4664 A' hA'
    have h3 : g * Polynomial.aeval map_zeta_ratio_inv_action Q / Polynomial.aeval map_zeta_ratio_inv_action P *
        (Polynomial.aeval map_zeta_ratio_inv_action P / (g * Polynomial.aeval map_zeta_ratio_inv_action Q)) = 1 := by
      field_simp
    have h4 := congrArg (wei_121 w) h3
    rw [map_mul, map_one] at h4
    by_contra eva_108
    have h5 : wei_121 w (g * Polynomial.aeval map_zeta_ratio_inv_action Q / Polynomial.aeval map_zeta_ratio_inv_action P) < 1 := lt_of_le_of_ne h1 eva_108
    have abv_100 : wei_121 w (g * Polynomial.aeval map_zeta_ratio_inv_action Q / Polynomial.aeval map_zeta_ratio_inv_action P) *
        wei_121 w (Polynomial.aeval map_zeta_ratio_inv_action P / (g * Polynomial.aeval map_zeta_ratio_inv_action Q)) < 1 :=
      calc _ ≤ wei_121 w (g * Polynomial.aeval map_zeta_ratio_inv_action Q / Polynomial.aeval map_zeta_ratio_inv_action P) * 1 := mul_le_mul' le_rfl h2
        _ < 1 := by rw [mul_one]; exact h5
    rw [h4] at abv_100
    exact lt_irrefl _ abv_100
  have h_le_6360 : wei_121 w (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] A) = 1 := by
    have h1 : MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] A =
        g * Polynomial.aeval map_zeta_ratio_inv_action Q / Polynomial.aeval map_zeta_ratio_inv_action P * MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] B := by
      rw [hu]
      field_simp
    rw [h1, map_mul, h_le_4685, h_loc_4403, one_mul]
  have h_loc_14464 := lt_of_le_of_lt (h_loc_977 A hA) h_lt_663
  have h_loc_12512 := lt_of_le_of_lt (h_loc_977 B hB) h_lt_663
  have h_loc_12915 : wei_121 w (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, 0] A) = 1 := by
    rw [← h_le_6360]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_le_6360]
    exact h_loc_14464
  have h_loc_13493 : wei_121 w (MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, 0] B) = 1 := by
    rw [← h_loc_4403]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_loc_4403]
    exact h_loc_12512
  have h_lt_395 : MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, 0] A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_loc_12915
    exact zero_ne_one h_loc_12915
  have h_ne_zero_269 : MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, 0] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_loc_13493
    exact zero_ne_one h_loc_13493
  obtain ⟨matrix_bound_le_polynomial_bound, h_loc_3274⟩ : ∃ x, x = MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] A := ⟨_, rfl⟩
  obtain ⟨EB, h_loc_9518⟩ : ∃ x, x = MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, η] B := ⟨_, rfl⟩
  obtain ⟨exists_preimage_of_mem_degree_zero, h_ne_zero_861⟩ : ∃ x, x = MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, 0] A := ⟨_, rfl⟩
  obtain ⟨constantZero_1, h_ne_155⟩ : ∃ x, x = MvPolynomial.aeval ![map_zeta_ratio_inv_action, 0, 0] B := ⟨_, rfl⟩
  rw [← h_loc_3274, ← h_loc_9518] at hu
  rw [← h_loc_9518] at h_loc_4403 h_ne_zero_971
  rw [← h_ne_zero_861] at h_loc_12915 h_lt_395
  rw [← h_ne_155] at h_loc_13493 h_ne_zero_269
  rw [← h_loc_3274, ← h_ne_zero_861] at h_loc_14464
  rw [← h_loc_9518, ← h_ne_155] at h_loc_12512
  refine ⟨P.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] A,
    Q.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] B, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, exists_mvpolynomial_of_bivariate, ← h_ne_zero_861, map_zero] at h1
    exact mul_ne_zero hPz h_lt_395 h1
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, exists_mvpolynomial_of_bivariate, ← h_ne_155, map_zero] at h1
    exact mul_ne_zero hQz h_ne_zero_269 h1
  · rw [map_mul, map_mul, hcomp, hcomp, exists_mvpolynomial_of_bivariate, exists_mvpolynomial_of_bivariate, ← h_ne_zero_861, ← h_ne_155]
    have key : g * (Polynomial.aeval map_zeta_ratio_inv_action Q * constantZero_1) / (Polynomial.aeval map_zeta_ratio_inv_action P * exists_preimage_of_mem_degree_zero) - 1 =
        ((matrix_bound_le_polynomial_bound - exists_preimage_of_mem_degree_zero) * constantZero_1 - exists_preimage_of_mem_degree_zero * (EB - constantZero_1)) / (EB * exists_preimage_of_mem_degree_zero) := by
      have h1 : g * (Polynomial.aeval map_zeta_ratio_inv_action Q * constantZero_1) / (Polynomial.aeval map_zeta_ratio_inv_action P * exists_preimage_of_mem_degree_zero) =
          g * Polynomial.aeval map_zeta_ratio_inv_action Q / Polynomial.aeval map_zeta_ratio_inv_action P * constantZero_1 / exists_preimage_of_mem_degree_zero := by
        ring
      rw [h1, hu]
      field_simp
      ring
    rw [key, map_div₀, map_mul, h_loc_4403, h_loc_12915, mul_one, div_one]
    calc wei_121 w ((matrix_bound_le_polynomial_bound - exists_preimage_of_mem_degree_zero) * constantZero_1 - exists_preimage_of_mem_degree_zero * (EB - constantZero_1))
        ≤ max (wei_121 w ((matrix_bound_le_polynomial_bound - exists_preimage_of_mem_degree_zero) * constantZero_1)) (wei_121 w (exists_preimage_of_mem_degree_zero * (EB - constantZero_1))) := Valuation.map_sub _ _ _
      _ < 1 := by
        rw [map_mul, map_mul, h_loc_13493, h_loc_12915, mul_one, one_mul]
        exact max_lt h_loc_14464 h_loc_12512

theorem eq_lex_log_neg_order (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem log_mul_eq_add (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    eta_100 (γ * δ) = eta_100 γ + eta_100 δ ∧ sum_109 (γ * δ) = sum_109 γ + sum_109 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add, and_self]

theorem value_lt_iff_log_order (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ < δ ↔ eta_100 γ < eta_100 δ ∨ (eta_100 γ = eta_100 δ ∧ sum_109 δ < sum_109 γ) := by
  rw [eq_lex_log_neg_order γ hγ, eq_lex_log_neg_order δ hδ, WithZero.coe_lt_coe,
    ← Multiplicative.toAdd_lt]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]
  rw [← eq_lex_log_neg_order γ hγ, ← eq_lex_log_neg_order δ hδ]

theorem lex_coordinates_one : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  simp only [eta_100, sum_109, one_ne_zero, dite_false]
  exact ⟨rfl, rfl⟩

theorem lt_one_iff_lex (γ : Γ) (hγ : γ ≠ 0) :
    γ < 1 ↔ eta_100 γ < 0 ∨ (eta_100 γ = 0 ∧ 0 < sum_109 γ) := by
  rw [value_lt_iff_log_order γ 1 hγ one_ne_zero, lex_coordinates_one.1, lex_coordinates_one.2]

theorem one_lt_iff_coordinates (γ : Γ) (hγ : γ ≠ 0) :
    1 < γ ↔ 0 < eta_100 γ ∨ (eta_100 γ = 0 ∧ sum_109 γ < 0) := by
  rw [value_lt_iff_log_order 1 γ one_ne_zero hγ, lex_coordinates_one.1, lex_coordinates_one.2]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

theorem exists_norm_mem_open_interval {p : ℕ} [Fact p.Prime] (m : ℝ) (hm : m < 1) :
    ∃ t : PadicAlgCl p, m < ‖t‖ ∧ ‖t‖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  set y := max m 0 with hy
  have hy1 : y < 1 := max_lt hm one_pos
  have hy0 : 0 ≤ y := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hy1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hnt : ‖t‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ht]
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ‖t‖ ≤ y := hc.trans (le_max_left _ _)
    have h2 : ‖t‖ ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 : y ^ (n + 1) ≤ y ^ n := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ n)
    linarith
  · by_contra hc
    push Not at hc
    have : 1 ≤ ‖t‖ ^ (n + 1) := one_le_pow₀ hc
    linarith


theorem local_section_valuation_spec {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (g : F) (hg : g ≠ 0) (A : ℝ) (B : ℤ) (m : ℝ)
    (hm : m < 1) (hA : ∀ ρ, SmallRangeSequence c 0 ρ → m < ‖if b then ρ else c / ρ‖ →
      eta_100 (H.v 0 ρ g) = A + B * Real.log ‖if b then ρ else c / ρ‖) :
    eta_100 (w g) = A ∧ sum_109 (w g) = B := by
  obtain ⟨r, hr, hρ⟩ := hG.2 g hg
  have hc := H.thin
  have key : ∀ t : PadicAlgCl p, max (max m r) ‖c‖ < ‖t‖ → ‖t‖ < 1 →
      ∃ ρ, SmallRangeSequence c 0 ρ ∧ ‖if b then ρ else c / ρ‖ = ‖t‖ := by
    intro t mem_base_of_mem_dvr_localizations height_pair_one
    have hct : ‖c‖ < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) mem_base_of_mem_dvr_localizations
    have exc_101 : t ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hct
      linarith [norm_nonneg c]
    cases b with
    | true =>
      refine ⟨t, ⟨Or.inr rfl, exc_101, height_pair_one, ?_⟩, by simp⟩
      simpa using hct
    | false =>
      have hc0 : c ≠ 0 := hG.1 rfl
      have hn : ‖c / t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr exc_101)]
        exact hct
      refine ⟨c / t, ⟨Or.inr rfl, div_ne_zero hc0 exc_101, hn, ?_⟩, ?_⟩
      · simp only [norm_zero, norm_div]
        rw [max_eq_right (by positivity), lt_div_iff₀ (norm_pos_iff.mpr exc_101)]
        calc ‖c‖ * ‖t‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left height_pair_one (norm_pos_iff.mpr hc0)
          _ = ‖c‖ := mul_one _
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_div_cancel₀ hc0]
  have hM : max (max m r) ‖c‖ < 1 := max_lt (max_lt hm hr) hc
  obtain ⟨t1, h_loc_5274, h12⟩ := exists_norm_mem_open_interval (p := p) _ hM
  obtain ⟨t2, h21, h_loc_5346⟩ := exists_norm_mem_open_interval (p := p) _ (max_lt hM h12)
  have h_ne_zero_751 : max (max m r) ‖c‖ < ‖t2‖ := lt_of_le_of_lt (le_max_left _ _) h21
  have h_loc_17291 : ‖t1‖ < ‖t2‖ := lt_of_le_of_lt (le_max_right _ _) h21
  obtain ⟨h_loc_7310, hA1, hn1⟩ := key t1 h_loc_5274 h12
  obtain ⟨rho_eq_of_mem_level_two, hA2, hn2⟩ := key t2 h_ne_zero_751 h_loc_5346
  have hm1 : m < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h_loc_5274
  have par_101 : m < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h_ne_zero_751
  have hr1 : r < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h_loc_5274
  have rea_104 : r < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h_ne_zero_751
  have e1 := hA h_loc_7310 hA1 (hn1 ▸ hm1)
  have e2 := hA rho_eq_of_mem_level_two hA2 (hn2 ▸ par_101)
  have f1 := hρ h_loc_7310 hA1 (hn1 ▸ hr1)
  have f2 := hρ rho_eq_of_mem_level_two hA2 (hn2 ▸ rea_104)
  rw [hn1] at e1 f1
  rw [hn2] at e2 f2
  have hpos : 0 < ‖t1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right _ _)) h_loc_5274
  have hx : Real.log ‖t1‖ < Real.log ‖t2‖ := Real.log_lt_log hpos h_loc_17291
  have h_loc_21923 : ((B : ℝ) - sum_109 (w g)) * (Real.log ‖t2‖ - Real.log ‖t1‖) = 0 := by
    linear_combination f2 - e2 - f1 + e1
  rcases mul_eq_zero.mp h_loc_21923 with h | h
  · have hB : (sum_109 (w g) : ℝ) = B := by linarith
    refine ⟨?_, by exact_mod_cast hB⟩
    rw [hB] at f1
    linarith
  · linarith

theorem valuation_at_zero_eq_radius {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c) (ρ : PadicAlgCl p)
    (hA : SmallRangeSequence c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have := H.pow_dvd_of_mem_sup_span 0 ρ hA (Polynomial.monomial 1 ρ)
  rw [Polynomial.support_monomial _ hρ, Finset.sup_singleton, Polynomial.coeff_monomial_same,
    Polynomial.aeval_monomial, pow_one, map_zero, sub_zero] at this
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hρ
  rwa [mul_div_cancel₀ _ hι] at this

theorem constant_lt_of_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c) (a ρ s t : PadicAlgCl p)
    (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg s]
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    simpa [zero_lt_iff] using hvt
  have hvs : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by simpa using hs
  rw [value_lt_iff_log_order _ _ hvs hvt, H.norm, H.norm]
  exact Or.inl (Real.log_lt_log (norm_pos_iff.mpr hs) h)

theorem local_section_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      sum_109 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  have := local_section_valuation_spec H b w hG (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
    (Real.log ‖t‖) 0 0 zero_lt_one
    (fun ρ _ _ => by simp [H.norm])
  exact_mod_cast this

theorem analytic_germ_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (w : Valuation F Γ)
    (hG : H.Germ true w) (b : PadicAlgCl p) (hz : z - algebraMap (PadicAlgCl p) F b ≠ 0) :
    sum_109 (w (z - algebraMap (PadicAlgCl p) F b)) = if ‖b‖ < 1 then 1 else 0 := by
  by_cases hb : ‖b‖ < 1
  · simp only [hb, ↓reduceIte]
    refine (local_section_valuation_spec H true w hG _ hz 0 1 ‖b‖ hb ?_).2
    intro ρ hA hρ
    simp only [ite_true] at hρ ⊢
    rw [Valuation.map_sub_eq_of_lt_left, valuation_at_zero_eq_radius H.toFermionicVacuumRelations ρ hA, H.norm]
    · simp
    · rw [valuation_at_zero_eq_radius H.toFermionicVacuumRelations ρ hA]
      exact constant_lt_of_norm_lt H.toFermionicVacuumRelations 0 ρ b ρ hρ
  · simp only [hb, ↓reduceIte]
    push Not at hb
    refine (local_section_valuation_spec H true w hG _ hz (Real.log ‖b‖) 0 0 zero_lt_one ?_).2
    intro ρ hA _
    rw [Valuation.map_sub_eq_of_lt_right, H.norm]
    · simp
    · rw [valuation_at_zero_eq_radius H.toFermionicVacuumRelations ρ hA]
      exact constant_lt_of_norm_lt H.toFermionicVacuumRelations 0 ρ ρ b (lt_of_lt_of_le hA.2.2.1 hb)

theorem section_germ_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (w : Valuation F Γ)
    (hG : H.Germ false w) (hz : z ≠ 0) : eta_100 (w z) = Real.log ‖c‖ ∧ sum_109 (w z) = -1 := by
  have hc0 : c ≠ 0 := hG.1 rfl
  refine local_section_valuation_spec H false w hG z hz (Real.log ‖c‖) (-1) 0 zero_lt_one ?_
  intro ρ hA _
  have hρ : ρ ≠ 0 := hA.2.1
  simp only [Bool.false_eq_true, ite_false]
  rw [valuation_at_zero_eq_radius H.toFermionicVacuumRelations ρ hA, H.norm, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hρ)]
  push_cast
  ring


def residue_indicator {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    Option (Option (prime_valuation_space p)) → ℤ
  | none => if ‖r‖ < 1 then 1 else 0
  | some none => if ‖r‖ ≤ 1 then -1 else 0
  | some (some q) => if ‖r - rep q‖ < 1 then 1 else 0

theorem norm_eq_one_of_near_rep {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q : prime_valuation_space p)
    (h : ‖r - rep q‖ < 1) : ‖r‖ = 1 := by
  have hq := norm_rep_eq_one q
  apply le_antisymm
  · calc ‖r‖ = ‖(r - rep q) + rep q‖ := by ring_nf
      _ ≤ max ‖r - rep q‖ ‖rep q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hq]; exact max_eq_right h.le
  · by_contra hr
    push Not at hr
    have : ‖rep q‖ < 1 :=
      calc ‖rep q‖ = ‖(rep q - r) + r‖ := by ring_nf
        _ ≤ max ‖rep q - r‖ ‖r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt (by rwa [norm_sub_rev]) hr
    linarith

theorem residue_eq_of_close_reps {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q q' : prime_valuation_space p)
    (h1 : ‖r - rep q‖ < 1) (h2 : ‖r - rep q'‖ < 1) : q = q' := by
  have h : ‖rep q - rep q'‖ < 1 :=
    calc ‖rep q - rep q'‖ = ‖(r - rep q') + -(r - rep q)‖ := by ring_nf
      _ ≤ max ‖r - rep q'‖ ‖-(r - rep q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by rw [norm_neg]; exact max_lt h2 h1
  exact (Quotient.out_equiv_out (s := padic_unit_setoid p)).mp h

theorem finite_near_representatives {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    {q : prime_valuation_space p | ‖r - rep q‖ < 1}.Finite :=
  Set.Subsingleton.finite fun q hq q' hq' => residue_eq_of_close_reps r q q' hq hq'

theorem finite_support_sum_eq_zero {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    (Function.support (residue_indicator r)).Finite ∧ ∑ᶠ d, residue_indicator r d = 0 := by
  have combine_arithmetic_bounds : (Function.support fun q : prime_valuation_space p => residue_indicator r (some (some q))).Finite := by
    refine (finite_near_representatives r).subset ?_
    intro q hq
    simp only [Function.mem_support, residue_indicator, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hq
    exact hq
  have hmid :
      (Function.support fun o : Option (prime_valuation_space p) => residue_indicator r (some o)).Finite := by
    refine ((combine_arithmetic_bounds.image some).insert none).subset ?_
    rintro (_ | q) hq
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have szp_100 : (Function.support (residue_indicator r)).Finite := by
    refine ((hmid.image some).insert none).subset ?_
    rintro (_ | o) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨o, ho, rfl⟩
  refine ⟨szp_100, ?_⟩
  rw [finsum_option (f := residue_indicator r) hmid,
    finsum_option (f := fun o => residue_indicator r (some o)) combine_arithmetic_bounds]
  have hq : (∑ᶠ q : prime_valuation_space p, residue_indicator r (some (some q))) =
      if ‖r‖ = 1 then 1 else 0 := by
    split_ifs with hr
    · set q0 : prime_valuation_space p := Quotient.mk (padic_unit_setoid p) ⟨r, hr⟩
      have h0 : ‖r - rep q0‖ < 1 := by
        have := Quotient.mk_out (s := padic_unit_setoid p) ⟨r, hr⟩
        rw [norm_sub_rev]
        exact this
      rw [finsum_eq_single _ q0]
      · simp [residue_indicator, h0]
      · intro q hq
        simp only [residue_indicator]
        exact ite_eq_right_iff.mpr fun h' => (hq (residue_eq_of_close_reps r q q0 h' h0)).elim
    · rw [finsum_eq_zero_of_forall_eq_zero]
      intro q
      simp only [residue_indicator]
      exact ite_eq_right_iff.mpr fun h' => (hr (norm_eq_one_of_near_rep r q h')).elim
  rw [hq]
  simp only [residue_indicator]
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem normalized_square_ratio_eq {F : Type} [Field F] (A X Y Z zp c : F) (hA : A ≠ 0) (hX : X ≠ 0)
    (int_109 : Z ≠ 0) (h_lt_49 : zp = Z / X) (spe_100 : (X * Z)⁻¹ = Y) (hc : c = A⁻¹ ^ 3) :
    Y / A * ((X + Z) / A) ^ 2 = c / zp * ((X + Z) / X) ^ 2 := by
  rw [← spe_100, h_lt_49, hc]
  field_simp

theorem ratio_section_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)}
    {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w) :
    eta_100 (w (some none) (X / Y)) = 0 ∧ sum_109 (w (some none) (X / Y)) = -1 := by
  have hG := h.base_prime_condition.1
  have hsum := h.indicator_decomposition.sum
  have height_bound_prod := h.indicator_decomposition.prod
  have hX : X ≠ 0 := by rintro rfl; simp at height_bound_prod
  have hY : Y ≠ 0 := by rintro rfl; simp at height_bound_prod
  have int_109 : Z ≠ 0 := by rintro rfl; simp at height_bound_prod
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.exi_138
    simp at this
    linarith
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have h_lt_49 : zp ≠ 0 := by rw [h.arithmetic_index_eq_add]; exact div_ne_zero int_109 hX
  have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  obtain ⟨h_le_1280, h_ne_208⟩ := section_germ_valuation h_arg_4213 (w (some none)) hG h_lt_49
  obtain ⟨nonvanishing_on_closed_ball_of_frequently, co_mul_vec_eq_map_of_real_mul_vec⟩ := local_section_valuation_bound h_arg_4213 false (w (some none)) hG (α⁻¹ ^ 3) hc
  set v := w (some none) with wed_100
  set A := algebraMap (PadicAlgCl p) F α with h_arg_14139
  set u := algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / zp with hu
  set η := Y / A with hη
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hc) h_lt_49
  have hvu : eta_100 (v u) = 0 ∧ sum_109 (v u) = 1 := by
    have e : u * zp = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) := div_mul_cancel₀ _ h_lt_49
    have m := log_mul_eq_add (v u) (v zp) ((Valuation.ne_zero_iff v).mpr hu0)
      ((Valuation.ne_zero_iff v).mpr h_lt_49)
    rw [← map_mul, e, nonvanishing_on_closed_ball_of_frequently, co_mul_vec_eq_map_of_real_mul_vec, h_le_1280, h_ne_208] at m
    constructor <;> linarith [m.1, m.2]
  have h_lt_744 : v zp < 1 := by
    rw [lt_one_iff_lex _ ((Valuation.ne_zero_iff v).mpr h_lt_49), h_le_1280]
    left
    apply Real.log_neg (norm_pos_iff.mpr hc) h_arg_4213.thin
  have h_loc_5124 : v (1 + zp) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> rw [Valuation.map_one]
    exact h_lt_744
  have h_ne_zero_75 : 1 + zp ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at h_loc_5124
    exact zero_ne_one h_loc_5124
  have e1 : 1 - η = (X + Z) / A := by
    rw [hη, eq_div_iff hA, sub_mul, one_mul, div_mul_cancel₀ _ hA]
    linear_combination -hsum
  have e2 : 1 + zp = (X + Z) / X := by
    rw [h.arithmetic_index_eq_add]
    field_simp
  have spe_100 : (X * Z)⁻¹ = Y := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination height_bound_prod
  have local_valuation_transfer_of_variable_family : η * (1 - η) ^ 2 = u * (1 + zp) ^ 2 := by
    rw [e1, e2, hη, hu]
    exact normalized_square_ratio_eq A X Y Z zp _ hA hX int_109 h.arithmetic_index_eq_add spe_100 (by rw [map_pow, map_inv₀, h_arg_14139])
  have hs : X / Y * ((1 + zp) * η) = 1 - η := by
    rw [e1, e2, hη]
    field_simp
  have hlt_103 : η ≠ 0 := div_ne_zero hY hA
  have h_loc_2176 : 1 - η ≠ 0 := by
    intro h0
    have : u * (1 + zp) ^ 2 = 0 := by rw [← local_valuation_transfer_of_variable_family, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact h_ne_zero_75 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h')
  have h_loc_24927 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr hlt_103
  have h_ne_zero_478 : v (1 - η) ≠ 0 := (Valuation.ne_zero_iff v).mpr h_loc_2176
  have com_102 : eta_100 (v η) + (eta_100 (v (1 - η)) + eta_100 (v (1 - η))) = 0 ∧
      sum_109 (v η) + (sum_109 (v (1 - η)) + sum_109 (v (1 - η))) = 1 := by
    have hl := congrArg v local_valuation_transfer_of_variable_family
    rw [map_mul, map_mul, pow_two, pow_two, map_mul, map_mul, h_loc_5124, one_mul, mul_one] at hl
    have m1 := log_mul_eq_add (v (1 - η)) (v (1 - η)) h_ne_zero_478 h_ne_zero_478
    have dot_product_singleton_words := log_mul_eq_add (v η) (v (1 - η) * v (1 - η)) h_loc_24927 (mul_ne_zero h_ne_zero_478 h_ne_zero_478)
    rw [hl, hvu.1, hvu.2, m1.1, m1.2] at dot_product_singleton_words
    exact ⟨dot_product_singleton_words.1.symm, dot_product_singleton_words.2.symm⟩
  have hb1 : v η < 1 ∧ v (1 - η) = 1 := by
    rcases lt_trichotomy (v η) 1 with hlt | heq | hgt
    · exact ⟨hlt, Valuation.map_one_sub_of_lt v hlt⟩
    · exfalso
      rw [heq, lex_coordinates_one.2] at com_102
      omega
    · exfalso
      have e : v (1 - η) = v η := by
        rw [Valuation.map_sub_eq_of_lt_right]
        rwa [Valuation.map_one]
      rw [e] at com_102
      rcases (one_lt_iff_coordinates _ h_loc_24927).mp hgt with h' | ⟨h', _⟩
      · linarith [com_102.1]
      · omega
  obtain ⟨_, hb⟩ := hb1
  rw [hb, lex_coordinates_one.1, lex_coordinates_one.2] at com_102
  have exists_bounded_automorphy_factor_1 := congrArg v hs
  rw [map_mul, map_mul, h_loc_5124, one_mul, hb] at exists_bounded_automorphy_factor_1
  have hs0 : v (X / Y) ≠ 0 := (Valuation.ne_zero_iff v).mpr (div_ne_zero hX hY)
  have m := log_mul_eq_add _ _ hs0 h_loc_24927
  rw [exists_bounded_automorphy_factor_1, lex_coordinates_one.1, lex_coordinates_one.2] at m
  constructor <;> linarith [m.1, m.2, com_102.1, com_102.2]

theorem ratio_section_parameter_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)}
    {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w)
    (r : PadicAlgCl p) (d : Option (Option (prime_valuation_space p))) :
    sum_109 (w d (X / Y - algebraMap (PadicAlgCl p) F r)) = residue_indicator r d := by
  have hz : X / Y - algebraMap (PadicAlgCl p) F r ≠ 0 := fun h0 =>
    h.exi_200.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap r)
  rcases d with _ | _ | q
  · exact analytic_germ_comparison h_arg_2295 (w none) h.analytic_matrix_bound_of_independence.1 r hz
  · obtain ⟨hl, ho⟩ := ratio_section_valuation h
    simp only [residue_indicator]
    have hX : X / Y ≠ 0 := by
      intro h0
      apply h.exi_200.free
      rw [h0]
      exact isAlgebraic_zero
    have hs0 : w (some none) (X / Y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hX
    have hs1 : 1 < w (some none) (X / Y) :=
      (one_lt_iff_coordinates _ hs0).mpr (Or.inr ⟨hl, by omega⟩)
    split_ifs with hr
    · have hlt : w (some none) (algebraMap (PadicAlgCl p) F r) < w (some none) (X / Y) := by
        by_cases tendsto_inv_pow_at_top_zero : r = 0
        · rw [tendsto_inv_pow_at_top_zero, map_zero, map_zero]
          exact lt_trans zero_lt_one hs1
        · obtain ⟨cl, co⟩ := local_section_valuation_bound h_arg_4213 false _ h.base_prime_condition.1 r tendsto_inv_pow_at_top_zero
          have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (by simpa using tendsto_inv_pow_at_top_zero)
          refine lt_of_le_of_lt (not_lt.mp fun h1 => ?_) hs1
          rcases (one_lt_iff_coordinates _ hn).mp h1 with h' | ⟨_, h'⟩
          · rw [cl] at h'
            linarith [Real.log_nonpos (norm_nonneg r) hr]
          · rw [co] at h'
            exact lt_irrefl _ h'
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, ho]
    · push Not at hr
      have tendsto_inv_pow_at_top_zero : r ≠ 0 := by
        rintro rfl
        simp at hr
        linarith
      obtain ⟨cl, co⟩ := local_section_valuation_bound h_arg_4213 false _ h.base_prime_condition.1 r tendsto_inv_pow_at_top_zero
      have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by simpa using tendsto_inv_pow_at_top_zero)
      have hlt : w (some none) (X / Y) < w (some none) (algebraMap (PadicAlgCl p) F r) := by
        rw [value_lt_iff_log_order _ _ hs0 hn, hl, cl]
        exact Or.inl (Real.log_pos hr)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt, co]
  · have e : X / Y - algebraMap (PadicAlgCl p) F r =
        (X / Y - algebraMap (PadicAlgCl p) F (rep q)) -
          algebraMap (PadicAlgCl p) F (r - rep q) := by
      rw [map_sub]
      ring
    rw [e]
    exact analytic_germ_comparison (centralizes_rational_vector q) _ (h.rational_prime_condition_1 q).1 (r - rep q) (e ▸ hz)

theorem ratio_section_germ {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)}
    {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w)
    (M : Multiset (PadicAlgCl p)) :
    (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod ≠ 0 ∧
      ∀ d, sum_109 (w d (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod) =
        (M.map fun r => residue_indicator r d).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, map_one]
    exact lex_coordinates_one.2
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : X / Y - algebraMap (PadicAlgCl p) F a ≠ 0 := fun h0 =>
      h.exi_200.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    refine ⟨mul_ne_zero ha ih.1, fun d => ?_⟩
    rw [map_mul, (log_mul_eq_add _ _ ((Valuation.ne_zero_iff _).mpr ha)
      ((Valuation.ne_zero_iff _).mpr ih.1)).2, ratio_section_parameter_bound h a d, ih.2 d]

theorem local_section_coordinate_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)}
    {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w)
    (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    Polynomial.aeval (X / Y) P ≠ 0 ∧ ∀ d, sum_109 (w d (Polynomial.aeval (X / Y) P)) =
      (P.roots.map fun r => residue_indicator r d).sum := by
  have e : Polynomial.aeval (X / Y) P = algebraMap (PadicAlgCl p) F P.leadingCoeff *
      (P.roots.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p))]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl' : algebraMap (PadicAlgCl p) F P.leadingCoeff ≠ 0 := by simpa using hl
  obtain ⟨h0, hd⟩ := ratio_section_germ h P.roots
  refine ⟨e ▸ mul_ne_zero hl' h0, fun d => ?_⟩
  rw [e, map_mul, (log_mul_eq_add _ _ ((Valuation.ne_zero_iff _).mpr hl')
    ((Valuation.ne_zero_iff _).mpr h0)).2, (analytic_section_ratio_estimate h).2.2.2.2 d _, hd d, zero_add]

theorem finite_support_and_finsum_zero {p : ℕ} [Fact p.Prime] (M : Multiset (PadicAlgCl p)) :
    (Function.support fun d => (M.map fun r => residue_indicator r d).sum).Finite ∧
      ∑ᶠ d, (M.map fun r => residue_indicator r d).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨hf, hs⟩ := finite_support_sum_eq_zero a
    refine ⟨(hf.union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hf ih.1, hs, ih.2, add_zero]

theorem ratio_germ_specialization {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)}
    {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w)
    (P Q : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    {d | sum_109 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, sum_109 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 := by
  obtain ⟨hP0, h_loc_13041⟩ := local_section_coordinate_condition h P hP
  obtain ⟨h_ne_zero_368, h_loc_7783⟩ := local_section_coordinate_condition h Q hQ
  have key : ∀ d, sum_109 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) =
      (P.roots.map fun r => residue_indicator r d).sum -
        (Q.roots.map fun r => residue_indicator r d).sum := by
    intro d
    have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q *
        Polynomial.aeval (X / Y) Q = Polynomial.aeval (X / Y) P := div_mul_cancel₀ _ h_ne_zero_368
    have m := log_mul_eq_add _ _
      ((Valuation.ne_zero_iff (w d)).mpr (div_ne_zero hP0 h_ne_zero_368))
      ((Valuation.ne_zero_iff (w d)).mpr h_ne_zero_368)
    rw [← map_mul, e, h_loc_13041 d, h_loc_7783 d] at m
    omega
  obtain ⟨f1, s1⟩ := finite_support_and_finsum_zero (p := p) P.roots
  obtain ⟨f2, s2⟩ := finite_support_and_finsum_zero (p := p) Q.roots
  constructor
  · change (Function.support fun d =>
      sum_109 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q))).Finite
    rw [funext key]
    exact (f1.union f2).subset (Function.support_sub _ _)
  · rw [finsum_congr key, finsum_sub_distrib f1 f2, s1, s2, sub_zero]

theorem ratio_section_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)} {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w) :
    ∀ P Q : Polynomial (PadicAlgCl p), P ≠ 0 → Q ≠ 0 →
      {d | sum_109 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, sum_109 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 ∧
      ((∀ d, w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) ≤ 1) →
        ∃ c : PadicAlgCl p, wei_121 w (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
          algebraMap (PadicAlgCl p) F c) < 1) := by
  intro P Q hP hQ
  obtain ⟨hfin, hsum⟩ := ratio_germ_specialization h P Q hP hQ
  refine ⟨hfin, hsum, ?_⟩
  intro hle
  have h_ne_zero_368 := (local_section_coordinate_condition h Q hQ).1
  obtain ⟨t, ht⟩ := h.base_prime_condition.2.2.2 _ (hle (some none))
  refine ⟨t, ?_⟩
  by_cases h_loc_11712 : P - Polynomial.C t * Q = 0
  · have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
        algebraMap (PadicAlgCl p) F t = 0 := by
      rw [sub_eq_zero.mp h_loc_11712, map_mul, Polynomial.aeval_C, mul_div_cancel_right₀ _ h_ne_zero_368, sub_self]
    rw [e, map_zero]
    exact zero_lt_one
  have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t =
        Polynomial.aeval (X / Y) (P - Polynomial.C t * Q) / Polynomial.aeval (X / Y) Q := by
    rw [map_sub, map_mul, Polynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ h_ne_zero_368]
  obtain ⟨h_loc_13710, hsum'⟩ := ratio_germ_specialization h _ Q h_loc_11712 hQ
  have hg0 : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t ≠ 0 := by
    rw [e]
    exact div_ne_zero (local_section_coordinate_condition h _ h_loc_11712).1 h_ne_zero_368
  rw [← e] at h_loc_13710 hsum'
  set f := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hf
  set g := f - algebraMap (PadicAlgCl p) F t with hg
  have hE := local_section_ratio_condition h
  have hD := analytic_section_ratio_estimate h
  by_contra hcon
  have hw0 : wei_121 w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  have hL : 0 ≤ eta_100 (wei_121 w g) := by
    by_contra hneg
    push Not at hneg
    exact hcon ((lt_one_iff_lex _ hw0).mpr (Or.inl hneg))
  have hgt : w (some none) g < 1 := ht
  have hct : ∀ d, w d (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro d
    by_cases t0 : t = 0
    · rw [t0, map_zero, map_zero]
      exact zero_le
    have hι : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using t0
    have hn : w d (algebraMap (PadicAlgCl p) F t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hι
    have hn' : w (some none) (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hι
    have h1 : w (some none) (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      have e' : algebraMap (PadicAlgCl p) F t = f - g := by rw [hg]; ring
      rw [e']
      exact (Valuation.map_sub _ _ _).trans (max_le (hle _) hgt.le)
    have level_ne_one : eta_100 (w (some none) (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact not_lt.mpr h1 ((one_lt_iff_coordinates _ hn').mpr (Or.inl hc))
    refine not_lt.mp fun h2 => ?_
    rcases (one_lt_iff_coordinates _ hn).mp h2 with h' | ⟨_, h'⟩
    · rw [hE d, ← hE (some none)] at h'
      linarith
    · rw [hD.2.2.2.2 d t] at h'
      exact lt_irrefl _ h'
  have hle' : ∀ d, w d g ≤ 1 := fun d =>
    (Valuation.map_sub _ _ _).trans (max_le (hle d) (hct d))
  have hlg : ∀ d, eta_100 (w d g) = 0 ∧ 0 ≤ sum_109 (w d g) := by
    intro d
    have hn : w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    have h1 : ¬ 1 < w d g := not_lt.mpr (hle' d)
    rw [one_lt_iff_coordinates _ hn] at h1
    have hl : eta_100 (w d g) = 0 :=
      le_antisymm (not_lt.mp fun hc => h1 (Or.inl hc)) (by rw [hE d]; exact hL)
    exact ⟨hl, not_lt.mp fun hc => h1 (Or.inr ⟨hl, hc⟩)⟩
  have hpos : 0 < sum_109 (w (some none) g) := by
    have hn : w (some none) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    rcases (lt_one_iff_lex _ hn).mp hgt with h' | ⟨_, h'⟩
    · linarith [(hlg (some none)).1]
    · exact h'
  have pairing_sub_left : (Function.support fun d => sum_109 (w d g)).Finite := h_loc_13710
  rw [finsum_eq_sum _ pairing_sub_left] at hsum'
  have hmem : some none ∈ pairing_sub_left.toFinset := pairing_sub_left.mem_toFinset.mpr (ne_of_gt hpos)
  have := Finset.single_le_sum (f := fun d => sum_109 (w d g)) (fun d _ => (hlg d).2) hmem
  simp only at this
  omega

theorem log_neg_of_lt_one_order_zero {γ : Γ} (h0 : γ ≠ 0) (finite_criterion_of_specialization : sum_109 γ = 0) (h1 : γ < 1) : eta_100 γ < 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    have h_loc_7076 : (ofLex (Multiplicative.toAdd a)).2 = 0 := by simpa [sum_109] using finite_criterion_of_specialization
    simp only [eta_100, WithZero.coe_ne_zero, WithZero.unzero_coe] at ⊢
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff] at h1
    rcases h1 with h | ⟨_, h⟩
    · simpa using h
    · simp only [ofLex_zero, Prod.snd_zero] at h
      omega

theorem lt_one_of_neg_log {γ : Γ} (h0 : γ ≠ 0) (hlg : eta_100 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    simp only [eta_100, WithZero.coe_ne_zero, WithZero.unzero_coe] at hlg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff]
    left
    simpa using hlg

theorem ratio_section_derivative_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z zp : F}
    {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)} {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w)
    (g : F) (hg : g ≠ 0) :
    ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q ≠ 0 ∧
      wei_121 w (g / (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) - 1) < 1 ∧
      ∀ d, w d g = w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) := by
  obtain ⟨P, Q, hP, hQ, hlt⟩ := ratio_section_identity h g hg
  set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with h_arg_1849
  have hgr : g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P = g / r := by
    rw [h_arg_1849, div_div_eq_mul_div]
  rw [hgr] at hlt
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨P, Q, hP, hQ, hr, hlt, fun d => ?_⟩
  by_cases hu : g / r - 1 = 0
  · rw [sub_eq_zero, div_eq_one_iff_eq hr] at hu
    rw [hu]
  · have hneg := log_neg_of_lt_one_order_zero ((Valuation.ne_zero_iff _).2 hu)
      ((analytic_section_ratio_estimate h).2.1 _) hlt
    have hd : w d (g / r - 1) < 1 :=
      lt_one_of_neg_log ((Valuation.ne_zero_iff _).2 hu) (by rw [local_section_ratio_condition h]; exact hneg)
    have h1 : w d (g / r) = 1 := by
      have : g / r = (g / r - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_one]),
        Valuation.map_one]
    calc w d g = w d (g / r * r) := by rw [div_mul_cancel₀ _ hr]
      _ = w d r := by rw [Valuation.map_mul, h1, one_mul]

theorem ratio_section_local_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_arg_2295 : AnalyticLocalSection l D (X / Y) (α⁻¹ ^ 3)} {h_arg_4213 : AnalyticLocalSection l D zp (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ q : prime_valuation_space p, AnalyticLocalSection l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (prime_valuation_space p)) → Valuation F Γ} (h : PadicSectionData α X Y Z zp h_arg_2295 h_arg_4213 centralizes_rational_vector w) :
    (∀ g, {d | sum_109 (w d g) ≠ 0}.Finite) ∧ (∀ g, ∑ᶠ d, sum_109 (w d g) = 0) ∧
    ∀ g, (∀ d, w d g ≤ 1) → ∃ c : PadicAlgCl p, wei_121 w (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · by_cases hg : g = 0
    · subst hg; simp [sum_109]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := ratio_section_derivative_bound h g hg
      simp_rw [hw]
      exact (ratio_section_estimate h P Q hP hQ).1
  · by_cases hg : g = 0
    · subst hg; simp [sum_109]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := ratio_section_derivative_bound h g hg
      simp_rw [hw]
      exact (ratio_section_estimate h P Q hP hQ).2.1
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    obtain ⟨P, Q, hP, hQ, hr, hlt, hw⟩ := ratio_section_derivative_bound h g hg0
    set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with h_arg_1849
    have hr1 : ∀ d, w d r ≤ 1 := fun d => by rw [← hw d]; exact hg d
    obtain ⟨c, hc⟩ := (ratio_section_estimate h P Q hP hQ).2.2 hr1
    have h_loc_10393 : wei_121 w r ≤ 1 := by
      show proj (w (some (some (tendsto_of_flat_valuation_transfer p))) r) ≤ 1
      calc proj (w (some (some (tendsto_of_flat_valuation_transfer p))) r) ≤ proj 1 := monotone_proj_1 (hr1 _)
        _ = 1 := map_one proj
    have hgr : wei_121 w (g - r) < 1 := by
      have : g - r = (g / r - 1) * r := by rw [sub_mul, div_mul_cancel₀ _ hr, one_mul]
      rw [this, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_loc_10393) hlt
    refine ⟨c, ?_⟩
    have : g - algebraMap (PadicAlgCl p) F c = (g - r) + (r - algebraMap (PadicAlgCl p) F c) := by
      ring
    rw [this]
    exact Valuation.map_add_lt _ hgr hc

theorem lex_coordinates_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      sum_109 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  constructor <;> simp [eta_100, sum_109]

theorem ord_zero_1 : sum_109 (0 : Γ) = 0 := by simp [sum_109]

theorem order_one_eq_zero : sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, (lex_coordinates_coe 1).2]
  simp

theorem lt_one_of_log_zero_order_pos {γ : Γ} (hl : eta_100 γ = 0) (ho : 0 < sum_109 γ) : γ < 1 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [ord_zero_1] at ho
    exact lt_irrefl _ ho
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  rw [(lex_coordinates_coe x).1] at hl
  rw [(lex_coordinates_coe x).2] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
    Prod.Lex.lt_iff]
  right
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hl, by omega⟩

theorem place_nonzero_constant_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) {c : PadicAlgCl p} (hc : c ≠ 0) :
    u (algebraMap (PadicAlgCl p) F c) = 1 := by
  have eva_108 : u (algebraMap (PadicAlgCl p) F c) ≠ 0 :=
    (Valuation.ne_zero_iff u).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hc)
  have hl := hu.1 (algebraMap (PadicAlgCl p) F c)
  have ho := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp eva_108
  rw [← hx] at hl ho ⊢
  rw [(lex_coordinates_coe x).1] at hl
  rw [(lex_coordinates_coe x).2, neg_eq_zero] at ho
  have h0 : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [show x = 1 from Multiplicative.toAdd.injective (by simpa using h0)]
  rfl

theorem residue_polynomial_eval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval s P) ≤ 1 := by
  have hc : ∀ c : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le
    · rw [place_nonzero_constant_eq_one hu h]
  have hs1 : u s ≤ 1 := by
    have : s = (s - algebraMap (PadicAlgCl p) F s0) + algebraMap (PadicAlgCl p) F s0 := by ring
    rw [this]
    exact (Valuation.map_add u _ _).trans (max_le hs.le (hc s0))
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le u fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hs1 _)

theorem aeval_congr_of_valuation_sub_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p))
    (hP : P.eval s0 ≠ 0) : u (Polynomial.aeval s P) = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s0) (p := P)
  have hPQ : Polynomial.aeval s P = (s - algebraMap (PadicAlgCl p) F s0) * Polynomial.aeval s Q +
      algebraMap (PadicAlgCl p) F (P.eval s0) := by
    have h2 : P = (Polynomial.X - Polynomial.C s0) * Q + Polynomial.C (P.eval s0) := by
      rw [← hQ]; ring
    conv_lhs => rw [h2]
    simp [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hPQ, Valuation.map_add_eq_of_lt_right, place_nonzero_constant_eq_one hu hP]
  rw [place_nonzero_constant_eq_one hu hP, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (residue_polynomial_eval hu hs Q)) hs

theorem exists_cubic_polynomial_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s : F} (hd : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {s}) F = 3)
    {g : F} (hg : g ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0 := by
  classical
  set E := IntermediateField.adjoin (PadicAlgCl p) {s} with hE
  have : Module.Finite E F := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set P := minpoly E g with hP
  set n := P.natDegree with hn
  have hc : ∀ k, ∃ r t : Polynomial (PadicAlgCl p), Polynomial.aeval s t ≠ 0 ∧
      ((P.coeff k : E) : F) = Polynomial.aeval s r / Polynomial.aeval s t := by
    intro k
    obtain ⟨r, t, h⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := PadicAlgCl p) ((P.coeff k : E) : F)).mp
        (P.coeff k).2
    by_cases ht : Polynomial.aeval s t = 0
    · exact ⟨0, 1, by simp, by rw [h, ht]; simp⟩
    · exact ⟨r, t, ht, h⟩
  choose r t ht exists_log_height_bound_of_monic using hc
  have hT : Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hA : ∀ k ∈ Finset.range (n + 1),
      Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) =
        ((P.coeff k : E) : F) * Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) := by
    intro k hk
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) t hk, exists_log_height_bound_of_monic k, map_mul, map_mul,
      div_mul_eq_mul_div, eq_div_iff (ht k)]
    ring
  refine ⟨n, fun k => r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i, ?_, ?_, ?_⟩
  · intro h0
    beta_reduce at h0
    have h1 := hA 0 (by simp)
    rw [h0, map_zero] at h1
    have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hg
    exact mul_ne_zero (fun h => hc0 (by exact_mod_cast h)) hT h1.symm
  · intro h0
    beta_reduce at h0
    have h1 := hA n (by simp)
    rw [h0, map_zero] at h1
    have hc1 : P.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hc1] at h1
    simp only [OneMemClass.coe_one, one_mul] at h1
    exact hT h1.symm
  · calc ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) * g ^ k
        = ∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * (P.coeff k • g ^ k) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hA k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
      _ = Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * Polynomial.aeval g P := by
          rw [← Finset.mul_sum, Polynomial.aeval_eq_sum_range (p := P), ← hn]
      _ = 0 := by rw [hP, minpoly.aeval, mul_zero]

theorem specialize_relation_at_residue {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) {g : F} {n : ℕ}
    {A : ℕ → Polynomial (PadicAlgCl p)}
    (hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0)
    (finite_criterion_of_specialization : sum_109 (u g) ≠ 0) : (A 0 * A n).IsRoot s0 := by
  by_contra hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] at hr
  have h1 : u g ≠ 1 := fun h => finite_criterion_of_specialization (by rw [h]; exact order_one_eq_zero)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have wed_100 : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Valuation.map_add_eq_of_lt_right,
        aeval_congr_of_valuation_sub_lt_one hu hs _ hr.1]
      rw [aeval_congr_of_valuation_sub_lt_one hu hs _ hr.1]
      refine Valuation.map_sum_lt u one_ne_zero fun k _ => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (residue_polynomial_eval hu hs _))
        (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero k))
    rw [hsum, map_zero] at wed_100
    exact zero_ne_one wed_100
  · have hg0 : u g ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have wed_100 : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = u g ^ n := by
      rw [Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow,
        aeval_congr_of_valuation_sub_lt_one hu hs _ hr.2, one_mul]
      rw [map_mul, map_pow, aeval_congr_of_valuation_sub_lt_one hu hs _ hr.2, one_mul]
      refine Valuation.map_sum_lt u (pow_ne_zero _ hg0) fun k hk => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (residue_polynomial_eval hu hs _))
        (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hk))
    rw [hsum, map_zero] at wed_100
    exact pow_ne_zero _ hg0 wed_100.symm

theorem cyclic_section_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {h_arg_2295 : ∀ j : Fin 3, AnalyticLocalSection l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ (j : Fin 3) (q : prime_valuation_space p), AnalyticLocalSection l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : Inv_100 α v h_arg_2295 centralizes_rational_vector) :
    ∀ g : F, {i | ∃ a, GeneratedFunctionAlgebra (inverse_cube_at_none α i) a ∧ sum_109 ((local_ratio_section h_arg_2295 centralizes_rational_vector i).u a g) ≠ 0}.Finite := by
  intro g
  classical
  by_cases hg : g = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨a, -, h⟩
    rw [hg, map_zero] at h
    exact h ord_zero_1
  have hrel : ∀ j : Fin 3, ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval (v j / v (j + 1)) (A k) * g ^ k = 0 :=
    fun j => exists_cubic_polynomial_relation (h.exi_200 j).deg hg
  choose n A h_ne_zero_861 hAn hsum using hrel
  let B : Finset (PadicAlgCl p) :=
    Finset.univ.biUnion fun j : Fin 3 => (A j 0 * A j (n j)).roots.toFinset
  let cls : PadicAlgCl p → prime_valuation_space p := fun x =>
    if hx : ‖x‖ = 1 then Quotient.mk (padic_unit_setoid p) ⟨x, hx⟩ else tendsto_of_flat_valuation_transfer p
  let f : Fin 3 × Option (PadicAlgCl p) → Fin 3 × Option (prime_valuation_space p) := fun i => (i.1, i.2.map cls)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ insert none (B.image some)).image f)).subset ?_
  rintro ⟨j, o⟩ ⟨a, ha, finite_criterion_of_specialization⟩
  rw [Finset.coe_image, Set.mem_image]
  cases o with
  | none => exact ⟨(j, none), by simp, rfl⟩
  | some q =>
    change GeneratedFunctionAlgebra 0 a at ha
    change sum_109 ((centralizes_rational_vector j q).u a g) ≠ 0 at finite_criterion_of_specialization
    obtain ⟨mat_106, h_loc_11950⟩ := (centralizes_rational_vector j q).place a ha
    have hs : (centralizes_rational_vector j q).u a (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a)) < 1 := by
      have he : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a) =
          v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q) -
            algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [he]
      exact lt_one_of_log_zero_order_pos (mat_106.1 _) (by rw [h_loc_11950]; norm_num)
    have scaled_root_bound := specialize_relation_at_residue mat_106 hs (hsum j) finite_criterion_of_specialization
    have hmem : rep q + a ∈ B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (h_ne_zero_861 j) (hAn j))).mpr scaled_root_bound)⟩
    refine ⟨(j, some (rep q + a)), by simp [hmem], ?_⟩
    have harnack_imaginary_part : ‖a‖ < 1 := ha.1
    have hq := norm_rep_eq_one q
    have hn1 : ‖rep q + a‖ = 1 := by
      have h1 := IsUltrametricDist.norm_add_le_max (rep q) a
      have h2 := IsUltrametricDist.norm_add_le_max (rep q + a) (-a)
      rw [add_neg_cancel_right, norm_neg, hq] at h2
      rw [hq] at h1
      apply le_antisymm
      · exact h1.trans (max_le le_rfl harnack_imaginary_part.le)
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h harnack_imaginary_part) (lt_irrefl _)
    have hc0 : cls (rep q + a) = Quotient.mk (padic_unit_setoid p) ⟨rep q + a, hn1⟩ := dif_pos hn1
    have hc : cls (rep q + a) = q := by
      rw [hc0]
      refine (Quotient.sound (s := padic_unit_setoid p) ?_).trans (Quotient.out_eq q)
      show ‖(rep q + a) - rep q‖ < 1
      rw [add_sub_cancel_left]
      exact harnack_imaginary_part
    show (j, some (cls (rep q + a))) = (j, some q)
    rw [hc]

theorem eq_one_of_components_zero_1 {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe g =>
    simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h2 : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by simpa using ho)
    have hg : g = 1 := by
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      rw [h2]
      rfl
    rw [hg]
    rfl

theorem order_one_2 : sum_109 (1 : Γ) = 0 := by
  simp [sum_109]
  rfl

theorem order_zero_6 : sum_109 (0 : Γ) = 0 := by
  simp [sum_109]

theorem place_algebra_map_eq_one_of_ne_zero_1 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  eq_one_of_components_zero_1 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem valuation_algebra_map_le_one_of_place_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_algebra_map_eq_one_of_ne_zero_1 hu hc).le

theorem eq_zero_of_const_valuation_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {c : K} (h : u (algebraMap K F c) < 1) : c = 0 := by
  by_contra hc
  rw [place_algebra_map_eq_one_of_ne_zero_1 hu hc] at h
  exact lt_irrefl _ h

theorem exists_residue_of_aeval_lt_one {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {g : F} (hg : u g ≤ 1) :
    ∀ (n : ℕ) (P : Polynomial K), P.natDegree = n → P ≠ 0 → u (Polynomial.aeval g P) < 1 →
      ∃ r : K, u (g - algebraMap K F r) < 1 := by
  intro n
  induction n with
  | zero =>
    intro P hn hP hlt
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.aeval_C] at hlt
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    exact absurd hlt (by rw [place_algebra_map_eq_one_of_ne_zero_1 hu hc]; exact lt_irrefl _)
  | succ n ih =>
    intro P hn hP hlt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    by_cases h1 : u (g - algebraMap K F r) < 1
    · exact ⟨r, h1⟩
    · have hle : u (g - algebraMap K F r) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le hg (valuation_algebra_map_le_one_of_place_1 hu r))
      have heq : u (g - algebraMap K F r) = 1 := le_antisymm hle (not_lt.mp h1)
      have h_ne_zero_368 : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro hQ
        rw [hQ, mul_zero] at hmul
        exact hP hmul.symm
      have hX : Polynomial.aeval g (Polynomial.X - Polynomial.C r) = g - algebraMap K F r := by
        simp
      refine ih _ ?_ h_ne_zero_368 ?_
      · rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
          Polynomial.natDegree_X_sub_C]
        rfl
      · rw [← hmul, map_mul, map_mul, hX, heq, one_mul] at hlt
        exact hlt

theorem valuation_aeval_le_one_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {g : F} (hg : u g ≤ 1) (P : Polynomial K) :
    u (Polynomial.aeval g P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_algebra_map_le_one_of_place_1 hu _) (pow_le_one' hg _)

theorem valuation_le_one_of_finite_extension {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (E : IntermediateField K F) [FiniteDimensional E F] (hE : ∀ e : E, e ≠ 0 → u (e : F) = 1)
    (g : F) : u g ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  have h0 := minpoly.aeval E g
  rw [(minpoly.monic hint).as_sum] at h0
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h0
  have hsum : u (∑ i ∈ Finset.range (minpoly E g).natDegree,
      algebraMap E F ((minpoly E g).coeff i) * g ^ i) < u g ^ (minpoly E g).natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt)))
    intro i hi
    rw [map_mul, map_pow]
    have hc : u (algebraMap E F ((minpoly E g).coeff i)) ≤ 1 := by
      by_cases h : (minpoly E g).coeff i = 0
      · simp [h]
      · exact (hE _ h).le
    calc u (algebraMap E F ((minpoly E g).coeff i)) * u g ^ i ≤ u g ^ i :=
          mul_le_of_le_one_left' hc
      _ < u g ^ (minpoly E g).natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have h1 := eq_neg_of_add_eq_zero_left h0
  rw [← map_pow, h1, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem ne_zero_of_order_ne_zero_1 {F : Type} [Field F] {u : Valuation F Γ} {g : F}
    (hg : sum_109 (u g) ≠ 0) : g ≠ 0 ∧ u g ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_zero, order_zero_6] at hg
    exact hg rfl
  · intro h
    rw [h, order_one_2] at hg
    exact hg rfl

theorem finite_extension_place_bound {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {symmetric_shear_conjugation : F} (h_arg_13087 : symmetric_shear_conjugation ≠ 0) (hg0 : u symmetric_shear_conjugation ≠ 1) {s : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {s}) F) (hs : u s ≤ 1) :
    ∃ b : K, u (s - algebraMap K F b) < 1 := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hP : ∀ P : Polynomial K, P ≠ 0 → u (Polynomial.aeval s P) = 1 := by
    intro P hP
    refine le_antisymm (valuation_aeval_le_one_18 hu hs P) (not_lt.mp fun hlt => ?_)
    obtain ⟨b, hb⟩ := exists_residue_of_aeval_lt_one hu hs _ P rfl hP hlt
    exact (not_lt.mpr (hno b)) hb
  have hE : ∀ e : IntermediateField.adjoin K {s}, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, t, exists_log_height_bound_of_monic⟩ := (IntermediateField.mem_adjoin_simple_iff K (e : F)).mp e.2
    have lie_bracket_eq_zero_of_ne : (e : F) ≠ 0 := by simpa using he
    have hr : r ≠ 0 := by rintro rfl; simp at exists_log_height_bound_of_monic; exact he exists_log_height_bound_of_monic
    have ht : t ≠ 0 := by rintro rfl; simp at exists_log_height_bound_of_monic; exact he exists_log_height_bound_of_monic
    rw [exists_log_height_bound_of_monic, map_div₀, hP r hr, hP t ht, div_one]
  have h1 := valuation_le_one_of_finite_extension u _ hE symmetric_shear_conjugation
  have h2 := valuation_le_one_of_finite_extension u _ hE symmetric_shear_conjugation⁻¹
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr h_arg_13087))] at h2
  exact hg0 (le_antisymm h1 h2)

theorem mul_congr_mod_maximal {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h_le_3732 : u h ≤ 1) :
    u (g * h - algebraMap K F (c * d)) < 1 := by
  have e : g * h - algebraMap K F (c * d) =
      (g - algebraMap K F c) * h + algebraMap K F c * (h - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hg h_le_3732
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (valuation_algebra_map_le_one_of_place_1 hu c)

theorem residue_div_of_unit {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h1 : u h = 1) :
    u (g / h - algebraMap K F (c / d)) < 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h1] at hh
    exact lt_irrefl _ hh
  have log_height_linear_family : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hd' : algebraMap K F d ≠ 0 := by simpa using hd
  have e : g / h - algebraMap K F (c / d) = ((g - algebraMap K F c) * algebraMap K F d
      - algebraMap K F c * (h - algebraMap K F d)) / (h * algebraMap K F d) := by
    rw [map_div₀]
    field_simp
    ring
  rw [e, map_div₀, map_mul, h1, place_algebra_map_eq_one_of_ne_zero_1 hu hd, one_mul, div_one]
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  apply max_lt
  · rw [map_mul, place_algebra_map_eq_one_of_ne_zero_1 hu hd, mul_one]; exact hg
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (valuation_algebra_map_le_one_of_place_1 hu c)

theorem norm_trichotomy {p : ℕ} [Fact p.Prime] {α a b c : PadicAlgCl p} (hα : 1 < ‖α‖)
    (hs : a + b + c = α) (hp : a * b * c = 1) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    (‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖α‖) ∨ (‖α‖ ≤ ‖b‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖b‖) ∨
      (‖α‖ ≤ ‖c‖ ∧ ‖b‖ < ‖α‖ ∧ ‖c‖ = ‖a‖) := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by rw [← norm_mul, ← norm_mul, hp, norm_one]
  have hbc : ‖b + c‖ ≤ max ‖b‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
  have hsum : a + (b + c) = α := by rw [← hs]; ring
  have hA : ‖α‖ ≤ ‖a‖ := by
    rw [← hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le le_rfl (hbc.trans (max_le hb hc)))
  have analytic_polynomial_condition_of_special_linear := norm_nonneg b
  have hc0 := norm_nonneg c
  have ha0 := norm_nonneg a
  have h_loc_15676 : ¬ (‖α‖ ≤ ‖b‖ ∧ ‖α‖ ≤ ‖c‖) := by
    rintro ⟨h1, h2⟩
    have h3 : ‖α‖ * ‖α‖ * ‖α‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
      mul_le_mul (mul_le_mul hA h1 (by positivity) ha0) h2 (by positivity) (by positivity)
    rw [hn] at h3
    nlinarith
  have heq : ∀ x : ℝ, ‖b + c‖ ≤ x → x < ‖a‖ → ‖a‖ = ‖α‖ := by
    intro x hx hxa
    have hlt : ‖b + c‖ < ‖a‖ := lt_of_le_of_lt hx hxa
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [hsum, max_eq_left hlt.le] at h1
    exact h1.symm
  by_cases h1 : ‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖
  · left
    exact ⟨h1.1, h1.2, heq _ hbc (max_lt (h1.1.trans_le hA) (h1.2.trans_le hA))⟩
  · right
    have h_mem_2233 : ‖α‖ ≤ ‖b‖ ∨ ‖α‖ ≤ ‖c‖ := by
      by_contra h
      simp only [not_or, not_le] at h
      exact h1 h
    rcases h_mem_2233 with hb1 | hc1
    · left
      have nonvanishing_on_closed_ball_of_frequently : ‖c‖ < ‖α‖ := not_le.mp fun h => h_loc_15676 ⟨hb1, h⟩
      refine ⟨hb1, nonvanishing_on_closed_ball_of_frequently, ?_⟩
      by_contra eva_108
      have hlt' : ‖b‖ < ‖a‖ := lt_of_le_of_ne hb (Ne.symm eva_108)
      have h2 := heq _ hbc (max_lt hlt' (nonvanishing_on_closed_ball_of_frequently.trans_le hA))
      linarith
    · right
      have hbl : ‖b‖ < ‖α‖ := not_le.mp fun h => h_loc_15676 ⟨h, hc1⟩
      refine ⟨hc1, hbl, ?_⟩
      by_contra eva_108
      have hlt' : ‖c‖ < ‖a‖ := lt_of_le_of_ne hc eva_108
      have h2 := heq _ hbc (max_lt (hbl.trans_le hA) hlt')
      linarith

theorem cyclic_ratio_section_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {h_arg_2295 : ∀ j : Fin 3, AnalyticLocalSection l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ (j : Fin 3) (q : prime_valuation_space p),
      AnalyticLocalSection l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : Inv_100 α v h_arg_2295 centralizes_rational_vector) {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb : ‖b‖ = 1) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, GeneratedFunctionAlgebra (inverse_cube_at_none α i) a ∧ ∀ g, u g ≤ 1 ↔ (local_ratio_section h_arg_2295 centralizes_rational_vector i).u a g ≤ 1 := by
  have hq : ‖rep (Quotient.mk (padic_unit_setoid p) ⟨b, hb⟩) - b‖ < 1 :=
    Quotient.mk_out (s := padic_unit_setoid p) ⟨b, hb⟩
  have hIn : GeneratedFunctionAlgebra (0 : PadicAlgCl p) (b - rep (Quotient.mk (padic_unit_setoid p) ⟨b, hb⟩)) :=
    ⟨by rw [norm_sub_rev]; exact hq, Or.inl rfl⟩
  refine ⟨(j, some (Quotient.mk (padic_unit_setoid p) ⟨b, hb⟩)), _, hIn, ?_⟩
  refine (h.quotient_size_bounds_1 j _).only _ u t hIn hu ?_ ht hη
  convert hs using 2
  rw [map_sub (algebraMap (PadicAlgCl p) F)]
  ring

theorem cyclic_section_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {h_arg_2295 : ∀ j : Fin 3, AnalyticLocalSection l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ (j : Fin 3) (q : prime_valuation_space p),
      AnalyticLocalSection l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : Inv_100 α v h_arg_2295 centralizes_rational_vector) {u : Valuation F Γ} (hu : Place_1 (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb1 : ‖b‖ < 1) (hb2 : ‖α⁻¹ ^ 3‖ < ‖b‖) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, GeneratedFunctionAlgebra (inverse_cube_at_none α i) a ∧ ∀ g, u g ≤ 1 ↔ (local_ratio_section h_arg_2295 centralizes_rational_vector i).u a g ≤ 1 :=
  ⟨(j, none), b, ⟨hb1, Or.inr hb2⟩, (h.scaled_auxiliary_size_bounds j).only b u t ⟨hb1, Or.inr hb2⟩ hu hs ht hη⟩

theorem cyclic_section_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {h_arg_2295 : ∀ j : Fin 3, AnalyticLocalSection l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {centralizes_rational_vector : ∀ (j : Fin 3) (q : prime_valuation_space p), AnalyticLocalSection l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : Inv_100 α v h_arg_2295 centralizes_rational_vector) :
    ∀ u, Place_1 (PadicAlgCl p) u → (∃ g, sum_109 (u g) ≠ 0) →
      ∃ i a, GeneratedFunctionAlgebra (inverse_cube_at_none α i) a ∧ ∀ g, u g ≤ 1 ↔ (local_ratio_section h_arg_2295 centralizes_rational_vector i).u a g ≤ 1 := by
  intro u hu hnt
  obtain ⟨symmetric_shear_conjugation, hg0⟩ := hnt
  obtain ⟨h_arg_13087, h_loc_18496⟩ := ne_zero_of_order_ne_zero_1 hg0
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.exi_138
    rw [norm_zero] at this
    linarith
  have h_loc_23093 : u (algebraMap (PadicAlgCl p) F α) = 1 := place_algebra_map_eq_one_of_ne_zero_1 hu hα0
  by_cases szp_100 : ∀ i, u (v i) ≤ 1
  · have bounded_field_representation_one : ∀ i, u (v i) = 1 := by
      intro i
      refine le_antisymm (szp_100 i) (not_lt.mp fun hlt => ?_)
      have hp := congrArg u (h.exi_200 i).prod
      rw [map_mul, map_mul, map_one] at hp
      have h1 : u (v i) * u (v (i + 1)) * u (v (i + 2)) < 1 :=
        mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hlt (szp_100 _)) (szp_100 _)
      rw [hp] at h1
      exact lt_irrefl _ h1
    have h_loc_525 : ∀ j : Fin 3, ∃ b : PadicAlgCl p,
        u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1 := by
      intro j
      have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl p) {v j / v (j + 1)}) F :=
        Module.finite_of_finrank_pos (by rw [(h.exi_200 j).deg]; norm_num)
      exact finite_extension_place_bound hu h_arg_13087 h_loc_18496 hfin (by rw [map_div₀, bounded_field_representation_one, bounded_field_representation_one, div_one])
    choose bs hbs using h_loc_525
    have hres : ∀ i : Fin 3, ∃ x : PadicAlgCl p, u (v i - algebraMap (PadicAlgCl p) F x) < 1 := by
      intro i
      have wed_100 : v i ^ 3 = (v i / v (i + 1)) / (v (i + 2) / v (i + 2 + 1)) := by
        have hp := (h.exi_200 i).prod
        have h1 : v i ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2 : v (i + 1) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2' : v (i + 2) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        rw [h3]
        field_simp
        linear_combination hp
      have h_loc_14487 : u (v i ^ 3 - algebraMap (PadicAlgCl p) F (bs i / bs (i + 2))) < 1 := by
        rw [wed_100]
        refine residue_div_of_unit hu (hbs i) (hbs (i + 2)) ?_
        rw [map_div₀, bounded_field_representation_one, bounded_field_representation_one, div_one]
      refine exists_residue_of_aeval_lt_one hu (bounded_field_representation_one i).le 3
        (Polynomial.X ^ 3 - Polynomial.C (bs i / bs (i + 2))) Polynomial.natDegree_X_pow_sub_C
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
      simpa using h_loc_14487
    choose r hr using hres
    have h_loc_8279 : ∀ j : Fin 3, r j + r (j + 1) + r (j + 2) = α := by
      intro j
      have e : algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α) =
          -((v j - algebraMap (PadicAlgCl p) F (r j)) +
            (v (j + 1) - algebraMap (PadicAlgCl p) F (r (j + 1))) +
            (v (j + 2) - algebraMap (PadicAlgCl p) F (r (j + 2)))) := by
        rw [map_sub, map_add, map_add, ← (h.exi_200 j).sum]
        ring
      have hlt : u (algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α)) < 1 := by
        rw [e, Valuation.map_neg]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hr j) (hr _)) (hr _)
      exact sub_eq_zero.mp (eq_zero_of_const_valuation_lt_one hu hlt)
    have h_loc_15513 : ∀ j : Fin 3, r j * r (j + 1) * r (j + 2) = 1 := by
      intro j
      have h2 := mul_congr_mod_maximal hu
        (mul_congr_mod_maximal hu (hr j) (hr (j + 1)) (szp_100 _)) (hr (j + 2)) (szp_100 _)
      rw [(h.exi_200 j).prod] at h2
      have hlt : u (algebraMap (PadicAlgCl p) F (1 - r j * r (j + 1) * r (j + 2))) < 1 := by
        rw [map_sub, map_one]
        exact h2
      exact (sub_eq_zero.mp (eq_zero_of_const_valuation_lt_one hu hlt)).symm
    have hr0 : ∀ j, r j ≠ 0 := fun j hj => by
      have := h_loc_15513 j
      rw [hj] at this
      simp at this
    have hsj : ∀ j : Fin 3, u (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (r j / r (j + 1))) < 1 :=
      fun j => residue_div_of_unit hu (hr j) (hr (j + 1)) (bounded_field_representation_one _)
    have h_loc_3516 : ∀ j : Fin 3, u (v (j + 2) / algebraMap (PadicAlgCl p) F α -
        algebraMap (PadicAlgCl p) F (r (j + 2) / α)) < 1 :=
      fun j => residue_div_of_unit hu (hr (j + 2))
        (by rw [sub_self, map_zero]; exact zero_lt_one) h_loc_23093
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖r i‖)
    have hpos : ∀ j, 0 < ‖r j‖ := fun j => norm_pos_iff.mpr (hr0 j)
    have hA : 0 < ‖α‖ := lt_trans zero_lt_one h.exi_138
    have hn : ‖r m‖ * ‖r (m + 1)‖ * ‖r (m + 2)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, h_loc_15513 m, norm_one]
    rcases norm_trichotomy h.exi_138 (h_loc_8279 m) (h_loc_15513 m) (hm _) (hm _) with
      ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩
    · refine cyclic_section_valuation_bound h hu (m + 2) _ _ ?_ ?_ ?_ (hsj _) (h_loc_3516 _)
      · rw [norm_div, h3, div_lt_one (hpos _), ha]
        exact hc
      · rw [ha] at hn
        have hinv : ‖α‖⁻¹ = ‖r (m + 1)‖ * ‖r (m + 2)‖ :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hn)
        rw [norm_div, h3, norm_pow, norm_inv, ha, div_eq_mul_inv,
          show ‖α‖⁻¹ ^ 3 = ‖α‖⁻¹ ^ 2 * ‖α‖⁻¹ by ring]
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hA)
        rw [hinv]
        have h1 := hpos (m + 1)
        have h2 := hpos (m + 2)
        nlinarith [mul_pos (mul_pos (mul_pos h2 h2) h1) (sub_pos.mpr hb),
          congrArg (· * ‖r (m + 2)‖) hn]
      · rw [norm_div, h4, div_lt_one hA]
        exact hb
    · refine cyclic_ratio_section_estimate h hu m _ _ ?_ ?_ (hsj _) (h_loc_3516 _)
      · rw [norm_div, ha, div_self (hpos _).ne']
      · rw [norm_div, div_lt_one hA]
        exact hc
    · refine cyclic_ratio_section_estimate h hu (m + 2) _ _ ?_ ?_ (hsj _) (h_loc_3516 _)
      · rw [norm_div, h3, ha, div_self (hpos _).ne']
      · rw [norm_div, h4, div_lt_one hA]
        exact hc
  · rw [not_forall] at szp_100
    obtain ⟨m, hm⟩ := szp_100
    rw [not_le] at hm
    have h_loc_15676 : ∃ j : Fin 3, 1 < u (v j) ∧ 1 < u (v (j + 1)) ∧ u (v (j + 2)) < 1 := by
      have eval2_smul_of_is_homogeneous := (h.exi_200 m).sum
      have projection_intertwines_matrix := congrArg u (h.exi_200 m).prod
      rw [map_mul, map_mul, map_one] at projection_intertwines_matrix
      by_cases h1 : 1 < u (v (m + 1))
      · refine ⟨m, hm, h1, not_le.mp fun hle => ?_⟩
        have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm h1.le) hle
        rw [projection_intertwines_matrix] at h5
        exact lt_irrefl _ h5
      · by_cases h2 : 1 < u (v (m + 2))
        · refine ⟨m + 2, h2, by rw [h3]; exact hm, ?_⟩
          rw [h4]
          refine not_le.mp fun hle => ?_
          have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hle) h2.le
          rw [projection_intertwines_matrix] at h5
          exact lt_irrefl _ h5
        · exfalso
          rw [not_lt] at h1 h2
          have e : v m = algebraMap (PadicAlgCl p) F α - v (m + 1) - v (m + 2) := by
            rw [← eval2_smul_of_is_homogeneous]; ring
          have hle : u (v m) ≤ 1 := by
            rw [e]
            exact (Valuation.map_sub _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le h_loc_23093.le h1)) h2)
          exact absurd hm (not_lt.mpr hle)
    obtain ⟨j, hj1, hj2, h_loc_7593⟩ := h_loc_15676
    refine cyclic_ratio_section_estimate h hu j (-1) 0 (by simp) (by simp) ?_ ?_
    · have hv1 : v (j + 1) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hj2
        exact absurd hj2 (not_lt.mpr zero_le)
      have e : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (-1) =
          (algebraMap (PadicAlgCl p) F α - v (j + 2)) / v (j + 1) := by
        rw [← (h.exi_200 j).sum]
        field_simp
        simp
      rw [e, map_div₀, div_lt_one₀ (lt_trans zero_lt_one hj2)]
      exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le h_loc_23093.le h_loc_7593.le)) hj2
    · rw [map_zero, sub_zero, map_div₀, h_loc_23093, div_one]
      exact h_loc_7593

end ValuationExtensions_3

theorem prime_valuation_property : prime_valuation_condition_16 := by
  intro hC hG hU h_finite_128 p _ F _ _ D l α x y hl hd hα
  classical
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  set v := ValuationExtensions_3.bounded_correspondence_of_pairing x y with wed_100
  have hT := ValuationExtensions_3.cyclic_indicator_decomposition hd hα
  have hE := fun j => ValuationExtensions_3.integral_plane_of_norm_gt_one (hT j) hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have h_loc_8971 : α ^ 3 ≠ 27 := by
    intro h
    have h1 : ‖α ^ 3‖ = ‖(27 : PadicAlgCl p)‖ := by rw [h]
    have h2 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      simpa using this
    rw [norm_pow] at h1
    have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ hα (by norm_num)
    linarith
  have h_loc_24952 : RegularDerivation D := h_finite_128 p F D α x y hd h_loc_8971
  have h_le_2680 : ∀ j : Fin 3, ∃ H : AnalyticLocalSection l D (v j / v (j + 1)) (α⁻¹ ^ 3),
      H.toFermionicVacuumRelations.AuxiliarySizeBounds (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      respects_degree_bound (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j => hC p F D l _ _ _ _ hl (hE j).1 (hE j).2.2
  choose h_arg_2295 hAF h_loc_6647 using h_le_2680
  have h_le_7493 : ∀ (j : Fin 3) (q : ValuationExtensions_3.prime_valuation_space p),
      ∃ H : AnalyticLocalSection l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (ValuationExtensions_3.rep (p := p) q)) 0,
      H.toFermionicVacuumRelations.AuxiliarySizeBounds (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      respects_degree_bound (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (ValuationExtensions_3.rep (p := p) q)) (0 : PadicAlgCl p)
        (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j q => hC p F D l _ _ _ _ hl ((hE j).2.1 _ (ValuationExtensions_3.norm_rep_eq_one q))
      (by rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact (hE j).2.2)
  choose centralizes_rational_vector hDF h_loc_19178 using h_le_7493
  have hW : ∀ (i : Fin 3 × Option (ValuationExtensions_3.prime_valuation_space p)) (b : Bool), ∃ w : Valuation F Γ,
      (b = false → ValuationExtensions_3.inverse_cube_at_none α i ≠ 0) → ValuationExtensions_3.local_section_valuation (ValuationExtensions_3.local_ratio_section h_arg_2295 centralizes_rational_vector i) b w := by
    intro i b
    by_cases hb : b = false → ValuationExtensions_3.inverse_cube_at_none α i ≠ 0
    · obtain ⟨w, hw⟩ := hG p F D l _ _ (ValuationExtensions_3.local_ratio_section h_arg_2295 centralizes_rational_vector i) b hb
      exact ⟨w, fun _ => hw⟩
    · exact ⟨(hG p F D l _ _ (ValuationExtensions_3.local_ratio_section h_arg_2295 centralizes_rational_vector i) true (by simp)).choose, fun h => absurd h hb⟩
  choose W hW using hW
  let cone_coordinate_coefficient : Fin 3 → Option (Option (ValuationExtensions_3.prime_valuation_space p)) → Valuation F Γ :=
    fun j d => W (ValuationExtensions_3.signed_prime_index j d).1 (ValuationExtensions_3.signed_prime_index j d).2
  have h_le_3989 : ∀ j : Fin 3, ValuationExtensions_3.PadicSectionData α (v j) (v (j + 1)) (v (j + 2)) (v (j + 2) / v (j + 2 + 1))
      (h_arg_2295 j) (h_arg_2295 (j + 2)) (centralizes_rational_vector j) (cone_coordinate_coefficient j) := by
    intro j
    have h_mem_894 : ValuationExtensions_3.IndicatorDecomposition D α (v (j + 2)) (v j) (v (j + 1)) := by
      have := hT (j + 2); rwa [h3, h4] at this
    exact
      { exists_monic_annihilator_of_commute := hl, flow := h_loc_24952, exi_138 := hα, exi_200 := hT j, indicator_decomposition := h_mem_894
        arithmetic_index_eq_add := by rw [h3]
        scaled_auxiliary_size_bounds := hAF j, scaled_ratio_condition := h_loc_6647 j
        quotient_size_bounds := by have := hAF (j + 2); rwa [h4] at this
        scaled_valuation_condition := by have := h_loc_6647 (j + 2); rwa [h4] at this
        quotient_size_bounds_1 := hDF j, ratio_sub_rep_condition := h_loc_19178 j
        analytic_matrix_bound_of_independence := hW (j, none) true (by simp)
        base_prime_condition := hW (j + 2, none) false (fun _ => hc0)
        rational_prime_condition_1 := fun q => hW (j, some q) true (by simp) }
  let S : Fin 3 → DirectionalValuationData p (PadicAlgCl p) F D := fun j =>
    { wei_121 := ValuationExtensions_3.wei_121 (cone_coordinate_coefficient j)
      δ0 := (centralizes_rational_vector j (ValuationExtensions_3.tendsto_of_flat_valuation_transfer p)).δ 0
      Dir := Option (Option (ValuationExtensions_3.prime_valuation_space p))
      w := cone_coordinate_coefficient j
      δ := ValuationExtensions_3.local_section_construction (h_arg_2295 j) (h_arg_2295 (j + 2)) (centralizes_rational_vector j)
      small := (ValuationExtensions_3.analytic_section_ratio_estimate (h_le_3989 j)).1
      sum_compl_eq_zero_1 := (ValuationExtensions_3.analytic_section_ratio_estimate (h_le_3989 j)).2.1
      size := ValuationExtensions_3.local_section_ratio_condition (h_le_3989 j)
      const := (ValuationExtensions_3.analytic_section_ratio_estimate (h_le_3989 j)).2.2.2.2
      scale := (ValuationExtensions_3.analytic_section_ratio_estimate (h_le_3989 j)).2.2.1
      value := by
        rintro (_ | _ | q)
        · exact (h_le_3989 j).analytic_matrix_bound_of_independence.2.2.2
        · exact (h_le_3989 j).base_prime_condition.2.2.2
        · exact ((h_le_3989 j).rational_prime_condition_1 q).2.2.2
      fin := (ValuationExtensions_3.ratio_section_local_bound (h_le_3989 j)).1
      sum := (ValuationExtensions_3.ratio_section_local_bound (h_le_3989 j)).2.1
      regular := (ValuationExtensions_3.ratio_section_local_bound (h_le_3989 j)).2.2
      mul_vec_projection := (ValuationExtensions_3.analytic_section_ratio_estimate (h_le_3989 j)).2.2.2.1
      ap := by
        rintro (_ | _ | q)
        · exact (h_le_3989 j).analytic_matrix_bound_of_independence.2.1
        · exact (h_le_3989 j).base_prime_condition.2.1
        · exact ((h_le_3989 j).rational_prime_condition_1 q).2.1
      compat := ValuationExtensions_3.ratio_section_coordinates (h_le_3989 j) hU }
  have map_product_le_add_degree_1 : ValuationExtensions_3.Inv_100 α v h_arg_2295 centralizes_rational_vector :=
    { exists_monic_annihilator_of_commute := hl, flow := h_loc_24952, exi_138 := hα, exi_200 := hT, scaled_auxiliary_size_bounds := hAF, scaled_ratio_condition := h_loc_6647, quotient_size_bounds_1 := hDF, ratio_sub_rep_condition := h_loc_19178 }
  let A : PolynomialReconstructionConditions l D :=
    { V := Fin 3
      finite := inferInstance
      root := 0
      S := S
      I := Fin 3 × Option (ValuationExtensions_3.prime_valuation_space p)
      z := ValuationExtensions_3.shifted_cyclic_ratio v
      c := ValuationExtensions_3.inverse_cube_at_none α
      H := ValuationExtensions_3.local_ratio_section h_arg_2295 centralizes_rational_vector
      is_term_eval_section := fun e => ValuationExtensions_3.signed_prime_index e.1 e.2
      inj := by
        rintro ⟨j, d⟩ ⟨j', d'⟩ h
        rcases d with _ | _ | q <;> rcases d' with _ | _ | q' <;>
          simp only [ValuationExtensions_3.signed_prime_index, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
            Option.some.injEq, add_left_inj] at h
        · subst h; rfl
        · subst h; rfl
        · obtain ⟨rfl, rfl⟩ := h; rfl
      exists_theta_mem_mul_with_smul_identity := by
        rintro ⟨j, _ | q⟩ (_ | _) hb
        · exact ⟨⟨j + 1, some none⟩, by simp [ValuationExtensions_3.signed_prime_index, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        · exact ⟨⟨j, none⟩, rfl⟩
        · exact absurd rfl (hb rfl)
        · exact ⟨⟨j, some (some q)⟩, rfl⟩
      germ := by
        rintro ⟨j, _ | _ | q⟩
        · exact ⟨(h_le_3989 j).analytic_matrix_bound_of_independence.1, rfl⟩
        · exact ⟨(h_le_3989 j).base_prime_condition.1, rfl⟩
        · exact ⟨((h_le_3989 j).rational_prime_condition_1 q).1, rfl⟩
      valuation_condition_at_each_index := by
        rintro ⟨j, _ | q⟩
        · exact (ValuationExtensions_3.large_parameter_indicator (l := l) (hT j) hα).1 _ (hAF j)
        · exact (ValuationExtensions_3.large_parameter_indicator (l := l) (hT j) hα).2 _ (ValuationExtensions_3.norm_rep_eq_one q) _ (hDF j q)
      two := by
        intro j
        refine ⟨fun b => if b then none else some none, ?_⟩
        rintro (_ | _ | q) h
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · exact absurd rfl h
      conn := by
        have step : ∀ j : Fin 3, ∃ d d', (ValuationExtensions_3.signed_prime_index (p := p) j d).1 = (ValuationExtensions_3.signed_prime_index (p := p) (j + 1) d').1 :=
          fun j => ⟨none, some none, by simp [ValuationExtensions_3.signed_prime_index, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        intro k
        fin_cases k
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (step 0)
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step 0)) (step 1)
      integral_coordinate_specialization := ValuationExtensions_3.cyclic_section_relation map_product_le_add_degree_1
      all := ValuationExtensions_3.cyclic_section_comparison map_product_le_add_degree_1 }
  refine ⟨A, ?_⟩
  rintro ⟨j, _ | q⟩
  · exact ⟨_, _, (hE j).1, hAF j, h_loc_6647 j⟩
  · exact ⟨_, _, (hE j).2.1 _ (ValuationExtensions_3.norm_rep_eq_one q), hDF j q, h_loc_19178 j q⟩

end w_arith.BaseValGeom
