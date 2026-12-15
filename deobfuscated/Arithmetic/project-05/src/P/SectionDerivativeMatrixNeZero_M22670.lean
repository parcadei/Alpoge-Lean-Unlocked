module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace valued_field_tower_of_restriction

section Gauss

variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) {a b : M}

theorem map_rat_mem_of_inv_nat_mem (hb : IndependentTriple O b) (q : ℚ) : (q : M) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := hb (C q) (by simpa using hq)
    rw [aeval_C, eq_ratCast] at h
    exact (O.valuation_le_one_iff _).1 h.le

theorem independent_triple_mem (hb : IndependentTriple O b) : b ∈ O :=
  (O.valuation_le_one_iff _).1 (by simpa using (hb X X_ne_zero).le)

omit [CharZero M] in
theorem inv_mem_of_valuation_eq_one_2 {u : M} (hu : O.valuation u = 1) : u⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])

omit [CharZero M] in
variable {O} in
theorem valuation_mul_lt_one_of_le_one_of_lt_one {x y : M} (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)) hx

def derivation_subalgebra (hb : IndependentTriple O b) (D : Derivation ℚ M M) : Subalgebra ℚ M where
  carrier := {r | r ∈ O ∧ D r ∈ O}
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  algebraMap_mem' q := by
    refine ⟨?_, ?_⟩
    · simpa using map_rat_mem_of_inv_nat_mem O hb q
    · rw [Derivation.map_algebraMap]
      exact zero_mem O

theorem binary_eval_mem_valuation_ring (T : Subalgebra ℚ M) (ha : a ∈ T) (hb : b ∈ T) (P : ℚ[X][X]) :
    aevalAeval b a P ∈ T := by
  have h : (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M) = T.val.comp (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩) := by
    apply (aevalAevalEquiv ℚ M).symm.injective
    simp [aevalAevalEquiv_symm_apply]
  rw [h]
  exact (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩ P).2

variable {O}

theorem aeval_aeval_eq_zero_or_pow_mul_unit (ha : O.valuation a < 1) (hb : IndependentTriple O b) (D : Derivation ℚ M M) (h_loc_21159 : D a ∈ O)
    (h_loc_20842 : D b ∈ O) (P : ℚ[X][X]) : aevalAeval b a P = 0 ∨ ∃ (t : ℕ) (u : M),
      O.valuation u = 1 ∧ D u ∈ O ∧ aevalAeval b a P = a ^ t * u := by
  have h_mem_745 : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hT : ∀ Q : ℚ[X][X], aevalAeval b a Q ∈ derivation_subalgebra O hb D :=
    binary_eval_mem_valuation_ring _ (show a ∈ derivation_subalgebra O hb D from ⟨h_mem_745, h_loc_21159⟩)
      (show b ∈ derivation_subalgebra O hb D from ⟨independent_triple_mem O hb, h_loc_20842⟩)
  induction P using Polynomial.recOnHorner with
  | M0 => exact Or.inl (map_zero _)
  | MC p c hp0 hc _ =>
    refine Or.inr ⟨0, _, ?_, (hT _).2, by rw [pow_zero, one_mul]⟩
    have hX : p = X * divX p := by simpa [hp0] using (X_mul_divX_add p).symm
    have hlt : O.valuation (aevalAeval b a p) < 1 := by
      rw [hX, map_mul]
      simpa using valuation_mul_lt_one_of_le_one_of_lt_one ha (hT (divX p)).1
    rw [map_add, aevalAeval_C, Valuation.map_add_eq_of_lt_right]
    · exact hb c hc
    · rwa [hb c hc]
  | MX p _ ih =>
    rcases ih with h | ⟨t, u, hu, h_loc_14607, h⟩
    · exact Or.inl (by rw [map_mul, h, zero_mul])
    · exact Or.inr ⟨t + 1, u, hu, h_loc_14607, by rw [map_mul, h]; simp; ring⟩

theorem log_deriv_pow_mul (D : Derivation ℚ M M) (ha0 : a ≠ 0) (t : ℕ) {u : M} (hu : u ≠ 0) :
    D (a ^ t * u) / (a ^ t * u) = t * (D a / a) + D u / u := by
  have ten_101 : ∀ n : ℕ, D (a ^ n) = n * a ^ n * (D a / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      field_simp
      push_cast
      ring
  rw [Derivation.leibniz, ten_101, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_algebraic_size_bound (ha : O.valuation a < 1) (ha0 : a ≠ 0) (hb : IndependentTriple O b) (D : Derivation ℚ M M)
    (h_loc_21159 : D a / a ∈ O) (h_loc_20842 : D b ∈ O) : ∀ g ∈ ℚ⟮a, b⟯, D g / g ∈ O := by
  have h_mem_745 : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have h_loc_3282 : D a ∈ O := by simpa [ha0] using mul_mem h_loc_21159 h_mem_745
  have exists_mvpolynomial_of_bivariate : ∀ r ∈ Algebra.adjoin ℚ {a, b}, r = 0 ∨ D r / r ∈ O := by
    intro r hr
    obtain ⟨P, rfl⟩ : ∃ P : ℚ[X][X], aevalAeval b a P = r := by
      have hle : Algebra.adjoin ℚ {a, b} ≤ (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M).range := by
        rw [Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        exacts [⟨X, by simp⟩, ⟨C X, by simp⟩]
      exact hle hr
    rcases aeval_aeval_eq_zero_or_pow_mul_unit ha hb D h_loc_3282 h_loc_20842 P with h | ⟨t, u, hu, h_loc_14607, h⟩
    · exact Or.inl h
    · right
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      rw [h, log_deriv_pow_mul D ha0 t hu0, div_eq_mul_inv (D u)]
      exact add_mem (mul_mem (natCast_mem O t) h_loc_21159) (mul_mem h_loc_14607 (inv_mem_of_valuation_eq_one_2 O hu))
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  rcases eq_or_ne s 0 with hs0 | hs0
  · simp [hs0]
  have h1 := (exists_mvpolynomial_of_bivariate r hr).resolve_left hr0
  have h2 := (exists_mvpolynomial_of_bivariate s hs).resolve_left hs0
  have hq : D (r / s) / (r / s) = D r / r - D s / s := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [hq]
  exact sub_mem h1 h2

end Gauss

section Jacobian

variable {M : Type} [Field M] [CharZero M] {a b : M}

theorem derivation_zero_on_adjoin_pair (D : Derivation ℚ M M) (h_loc_21159 : D a = 0) (h_loc_20842 : D b = 0) :
    ∀ g ∈ ℚ⟮a, b⟯, D g = 0 := by
  have exists_mvpolynomial_of_bivariate : ∀ r ∈ Algebra.adjoin ℚ {a, b}, D r = 0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [h_loc_21159, h_loc_20842]
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rw [Derivation.leibniz_div, exists_mvpolynomial_of_bivariate r hr, exists_mvpolynomial_of_bivariate s hs]
  simp

theorem derivation_constraint_of_etale (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) (D : Derivation ℚ M M)
    (h_loc_21159 : D a = 0) (h_loc_20842 : D b = 0) (w : M) : D w = 0 := by
  have hint := (halg w).isIntegral
  have hsep : (minpoly ℚ⟮a, b⟯ w).Separable := (minpoly.irreducible hint).separable
  have h0 : (D.compAlgebraMap ℚ⟮a, b⟯).mapCoeffs (minpoly ℚ⟮a, b⟯ w) = 0 := by
    ext i
    simp [derivation_zero_on_adjoin_pair D h_loc_21159 h_loc_20842 _ (coeff (minpoly ℚ⟮a, b⟯ w) i).2]
  have h := D.apply_aeval_eq w (minpoly ℚ⟮a, b⟯ w)
  rw [minpoly.aeval, map_zero, h0] at h
  simp only [map_zero, zero_add, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval _ w))

theorem section_derivative_matrix_ne_zero (P : GaloisEquivariantPlaneData M) (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) : P.exists_section_derivative_matrix a b ≠ 0 := by
  intro blo_104
  unfold GaloisEquivariantPlaneData.exists_section_derivative_matrix at blo_104
  obtain ⟨h1x, h_loc_11266, h_le_8449, h_loc_21959⟩ := P.dual
  have hE := derivation_constraint_of_etale halg (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; linear_combination blo_104)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
  have hb1 : P.D₁ b = 0 := by simpa [h_loc_11266, h_loc_21959] using hE P.y
  have hb2 : P.D₂ b = 0 := by simpa [h1x, h_le_8449] using hE P.x
  have hF := derivation_constraint_of_etale halg (P.D₂ a • P.D₁ - P.D₁ a • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
    (by simp [hb1, hb2])
  have harnack_imaginary_part : P.D₁ a = 0 := by simpa [h_loc_11266, h_loc_21959] using hF P.y
  have h := derivation_constraint_of_etale halg P.D₁ harnack_imaginary_part hb1 P.x
  rw [h1x] at h
  exact one_ne_zero h

def plane_directional_derivation (P : GaloisEquivariantPlaneData M) (a b : M) : Derivation ℚ M M :=
  (a / P.exists_section_derivative_matrix a b) • (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)

def derivative_degree_height_bounds (P : GaloisEquivariantPlaneData M) (a b : M) : Derivation ℚ M M :=
  (P.exists_section_derivative_matrix a b)⁻¹ • (P.D₁ a • P.D₂ - P.D₂ a • P.D₁)

theorem first_coordinate_derivative (P : GaloisEquivariantPlaneData M) (w : M) :
    plane_directional_derivation P a b w = a / P.exists_section_derivative_matrix a b * (P.D₂ b * P.D₁ w - P.D₁ b * P.D₂ w) := by
  simp [plane_directional_derivation]

theorem second_coordinate_derivative (P : GaloisEquivariantPlaneData M) (w : M) :
    derivative_degree_height_bounds P a b w = (P.exists_section_derivative_matrix a b)⁻¹ * (P.D₁ a * P.D₂ w - P.D₂ a * P.D₁ w) := by
  simp [derivative_degree_height_bounds]

theorem plane_log_deriv_determinant (P : GaloisEquivariantPlaneData M) (ha : a ≠ 0) (blo_104 : P.exists_section_derivative_matrix a b ≠ 0) (s t : M) :
    P.exists_section_derivative_matrix s t / (s * t) = P.exists_section_derivative_matrix a b / a * (plane_directional_derivation P a b s / s * (derivative_degree_height_bounds P a b t / t) -
      derivative_degree_height_bounds P a b s / s * (plane_directional_derivation P a b t / t)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [first_coordinate_derivative, first_coordinate_derivative, second_coordinate_derivative, second_coordinate_derivative]
  unfold GaloisEquivariantPlaneData.exists_section_derivative_matrix at blo_104 ⊢
  field_simp
  ring

end Jacobian

theorem algebraic_over_adjoin_pair {K : Type} [Field K] [CharZero K] {π z : K}
    (h : ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w) (w : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ w := by
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ K := ⟨h⟩
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ (AlgebraicClosure K) := .trans ℚ⟮π, z⟯ K _
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have is_unit_of_matrix_base_change : ℚ⟮π, z⟯.map φ =
      ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ := by
    rw [adjoin_map, Set.image_pair]
    rfl
  rw [← is_unit_of_matrix_base_change]
  obtain ⟨p, hp0, hlo_148⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮π, z⟯) w
  let e := equivMap ℚ⟮π, z⟯ φ
  refine ⟨p.map (e : ℚ⟮π, z⟯ →+* ℚ⟮π, z⟯.map φ), (Polynomial.map_ne_zero_iff e.injective).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at hlo_148
  convert hlo_148 using 2
  ext c
  simp [e, φ, IsScalarTower.algebraMap_apply ℚ⟮π, z⟯ K (AlgebraicClosure K)]

end valued_field_tower_of_restriction

open valued_field_tower_of_restriction in
theorem frame_index_map : valued_field_tower_of_restriction := by
  intro hLog h_le_8207 h_loc_14801 K _ _ P O hfin height_ratio_le
  obtain ⟨hO, z, hz⟩ := height_ratio_le
  obtain ⟨π, uniformizer_ne_zero_1, h_loc_6046, h_arg_3779, halg⟩ := h_loc_14801 K P O z hfin hO hz
  obtain ⟨P', O', hx, hy, hcomap, hD⟩ := h_le_8207 K P O
  have hle : ∀ w, O'.valuation (algebraMap K _ w) ≤ 1 ↔ O.valuation w ≤ 1 := by
    intro w
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hcomap]
    rfl
  have hequiv : (O'.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv O.valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {w} => hle w
  have hlt : ∀ w, O'.valuation (algebraMap K _ w) < 1 ↔ O.valuation w < 1 := fun w =>
    Valuation.isEquiv_iff_val_lt_one.1 hequiv
  have heq : ∀ w, O'.valuation (algebraMap K _ w) = 1 ↔ O.valuation w = 1 := fun w =>
    Valuation.isEquiv_iff_val_eq_one.1 hequiv
  have hme_109 : IndependentTriple O' (algebraMap K (AlgebraicClosure K) z) := fun p hp => by
    rw [aeval_algebraMap_apply, heq]
    exact hz p hp
  have h_lt_79 : O'.valuation (algebraMap K (AlgebraicClosure K) π) < 1 := (hlt π).2 h_loc_6046
  have h_ne_zero_1143 : algebraMap K (AlgebraicClosure K) π ≠ 0 := (_root_.map_ne_zero _).2 uniformizer_ne_zero_1
  have h_loc_1699 := algebraic_over_adjoin_pair halg
  have h_loc_2086 : ∀ u v, P'.exists_section_derivative_matrix (algebraMap K _ u) (algebraMap K _ v) = algebraMap K _ (P.exists_section_derivative_matrix u v) := by
    intro u v
    simp only [GaloisEquivariantPlaneData.exists_section_derivative_matrix, (hD _).1, (hD _).2, map_sub, map_mul]
  have hJ' := section_derivative_matrix_ne_zero P' h_loc_1699
  have blo_104 : P.exists_section_derivative_matrix π z ≠ 0 := fun h => hJ' (by rw [h_loc_2086, h, map_zero])
  refine ⟨π, (O.valuation_le_one_iff _).1 h_loc_6046.le, z, independent_triple_mem O hz, P', O', hx, hy, hcomap, ?_⟩
  rintro φ ⟨n, c, u, v, hc, hφ⟩
  set a := algebraMap K (AlgebraicClosure K) π with ha
  set b := algebraMap K (AlgebraicClosure K) z with hb
  have hA : ∀ g ∈ ℚ⟮a, b⟯, plane_directional_derivation P' a b g / g ∈ O' := by
    refine derivation_algebraic_size_bound h_lt_79 h_ne_zero_1143 hme_109 _ ?_ ?_
    · rw [first_coordinate_derivative, show P'.D₂ b * P'.D₁ a - P'.D₁ b * P'.D₂ a = P'.exists_section_derivative_matrix a b by
        unfold GaloisEquivariantPlaneData.exists_section_derivative_matrix; ring, div_mul_cancel₀ _ hJ', div_self h_ne_zero_1143]
      exact one_mem O'
    · rw [first_coordinate_derivative, show P'.D₂ b * P'.D₁ b - P'.D₁ b * P'.D₂ b = 0 by ring, mul_zero]
      exact zero_mem O'
  have hB : ∀ g ∈ ℚ⟮a, b⟯, derivative_degree_height_bounds P' a b g / g ∈ O' := by
    refine derivation_algebraic_size_bound h_lt_79 h_ne_zero_1143 hme_109 _ ?_ ?_
    · rw [second_coordinate_derivative, show P'.D₁ a * P'.D₂ a - P'.D₂ a * P'.D₁ a = 0 by ring, mul_zero,
        zero_div]
      exact zero_mem O'
    · rw [second_coordinate_derivative, show P'.D₁ a * P'.D₂ b - P'.D₂ a * P'.D₁ b = P'.exists_section_derivative_matrix a b by rfl,
        inv_mul_cancel₀ hJ']
      exact one_mem O'
  have h1 : ∀ s, plane_directional_derivation P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (map_rat_mem_of_inv_nat_mem O' hme_109) hA s (h_loc_1699 s)
  have h2 : ∀ s, derivative_degree_height_bounds P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (map_rat_mem_of_inv_nat_mem O' hme_109) hB s (h_loc_1699 s)
  set m := ∑ i, c i * (plane_directional_derivation P' a b (u i) / u i * (derivative_degree_height_bounds P' a b (v i) / v i) -
    derivative_degree_height_bounds P' a b (u i) / u i * (plane_directional_derivation P' a b (v i) / v i)) with hm
  have h_measurable_34 : algebraMap K _ φ = P'.exists_section_derivative_matrix a b / a * m := by
    rw [hφ, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [plane_log_deriv_determinant P' h_ne_zero_1143 hJ']
    ring
  have h_cont_63 : O'.valuation m < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ =>
    valuation_mul_lt_one_of_le_one_of_lt_one (hc i) (sub_mem (mul_mem (h1 _) (h2 _)) (mul_mem (h2 _) (h1 _)))
  have hm' : algebraMap K _ (φ * π / P.exists_section_derivative_matrix π z) = m := by
    rw [map_div₀, map_mul, ← h_loc_2086, ← ha, ← hb, h_measurable_34]
    field_simp
  have h_loc_18716 : O.valuation (φ * π / P.exists_section_derivative_matrix π z) < 1 := (hlt _).1 (hm' ▸ h_cont_63)
  have hc' := h_arg_3779 _ h_loc_18716
  refine ⟨φ / P.exists_section_derivative_matrix π z, ?_, (div_mul_cancel₀ φ blo_104).symm⟩
  rwa [show φ * π / P.exists_section_derivative_matrix π z / π = φ / P.exists_section_derivative_matrix π z by field_simp] at hc'

end w_arith.Deduction_1.RationalValues_1
