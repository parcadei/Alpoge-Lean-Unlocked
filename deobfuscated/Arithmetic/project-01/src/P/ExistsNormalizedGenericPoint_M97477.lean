import P.SublatticeShiftAndTailConditions_M24443
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing SmoothHypersurfaces_1
namespace ProjectiveVarieties_1.NumberFieldPolynomials_5
variable {N n d a b : ℕ} {L : Type} [Field L]

def exists_polynomial_of_unit_derivative (t : Lˣ) (g : GL (Fin N) L) : GL (Fin N) L := ⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by simp [smul_smul], by simp [smul_smul]⟩

theorem move_scalar_mul_gen (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (mv : polynomial_analytic_condition_1) {J : Type} {G : J → is_polynomial_map N L} (h : ∀ j, (G j).IsHomogeneous d) (t : Lˣ) (g : GL (Fin N) L) :
    move (exists_polynomial_of_unit_derivative t g) (gen G) = move g (gen G) := by
  have s : ∀ j, subst (exists_polynomial_of_unit_derivative t g).val (G j) = C ((t : L) ^ d) * subst g.val (G j) := fun j => (exists_subst_hom_preserving_constant N L (G j)).2.2.2.1 t g.val d (h j)
  have s' : ∀ j, subst g.val (G j) = C (((t : L) ^ d)⁻¹) * subst (exists_polynomial_of_unit_derivative t g).val (G j) := fun j => by
    rw [s, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ t.ne_zero), map_one, one_mul]
  rw [← (mv N L ⊥ (exists_polynomial_of_unit_derivative t g)).2.2.2.2.1 J G, ← (mv N L ⊥ g).2.2.2.2.1 J G]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) <;> rintro _ ⟨j, rfl⟩
  · exact Set.mem_of_eq_of_mem (s j) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  · exact Set.mem_of_eq_of_mem (s' j) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

theorem move_substitution_eq_move (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (mv : polynomial_analytic_condition_1) {J : Ideal (is_polynomial_map N L)} (h : IntegralProjectiveFamily n d a b J) (t : Lˣ) (g : GL (Fin N) L) :
    move (exists_polynomial_of_unit_derivative t g) J = move g J := by
  obtain ⟨ι, G, hG, rfl⟩ : ∃ (ι : Type) (G : ι → is_polynomial_map N L), (∀ j, (G j).IsHomogeneous d) ∧ J = exists_nsmul_mem_lattice_span (gen G) :=
    ⟨{f : is_polynomial_map N L // f ∈ J ∧ f.IsHomogeneous d}, Subtype.val, fun j => j.2.2,
      Ideal.ext fun f => (h.cut f).trans (by rw [gen, Subtype.range_val_subtype]; rfl)⟩
  rw [← (mv N L (gen G) (exists_polynomial_of_unit_derivative t g)).2.2.2.1, ← (mv N L (gen G) g).2.2.2.1, move_scalar_mul_gen exists_subst_hom_preserving_constant mv hG]

theorem exists_primitive_residue_multiple (O : ValuationSubring L) (l : Fin N) (g : GL (Fin N) L) :
    ∃ (t : Lˣ) (M : Matrix (Fin N) (Fin N) O), M.map O.subtype = (exists_polynomial_of_unit_derivative t g).val ∧ ∃ i j, IsUnit (M i j) := by
  have : Nonempty (Fin N) := ⟨l⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin N × Fin N => O.valuation (g.val p.1 p.2)
  have z : g.val p.1 p.2 ≠ 0 := fun z => g.ne_zero (Matrix.ext fun i j => by simpa [z] using hp (i, j))
  have m : ∀ i j, (g.val p.1 p.2)⁻¹ * g.val i j ∈ O := fun i j => by
    obtain ⟨c, e⟩ := (O.valuation_le_iff _ _).1 (hp (i, j))
    rw [← e, mul_comm, mul_inv_cancel_right₀ z]
    exact c.2
  refine ⟨Units.mk0 _ (inv_ne_zero z), .of fun i j => ⟨_, m i j⟩, Matrix.ext fun i j => rfl, p.1, p.2, ?_⟩
  rw [show Matrix.of (fun i j => (⟨_, m i j⟩ : O)) p.1 p.2 = 1 from Subtype.ext (inv_mul_cancel₀ z)]
  exact isUnit_one

theorem exi_109 (st : analytic_polynomial_condition_14) {J : Ideal (is_polynomial_map N L)} (h : IntegralProjectiveFamily n d a b J) (l : Fin N) : ∃ (k : Type) (_ : Field k) (φ : L →+* k) (x : Fin N → k), power_series_evaluation_condition J φ x := by
  by_contra n
  obtain ⟨e, he⟩ := (st N L J).2.2.2.2.1 1 (fun k _ φ x o => (n ⟨k, _, φ, x, o⟩).elim) l
  obtain ⟨P, p, q, r⟩ := h.integral L (RingHom.id L)
  refine X_ne_zero l (r _ (p.mem_of_pow_mem e ((q _).2 fun _ => ⟨0, ?_⟩)) (isHomogeneous_X L l))
  simpa only [map_id, mul_one, pow_zero, one_mul] using Ideal.mem_map_of_mem (map (RingHom.id L)) he

theorem prime_specialization_of_uniformizer (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (st : analytic_polynomial_condition_14) (mv : polynomial_analytic_condition_1) (com_124 : integral_projective_family_move_1) (vb : nonzero_val_witness_condition) (mm : local_ideal_condition_of_flat_projective_family) (bounded_relation_complexity_of_section_coordinate : characteristic_radius_condition)
    (h_loc_1047 : valuation_bound_and_det_unit_condition) : FilteredValuationUnit := by
  intro N n d a b e L _ O _ I I' γ g a0 can exists_polynomial_mobius_transform dyadic_quadratic_valuation_bound fl eq
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e', γ', matrix_mul_left_cancel_of_injective⟩ := dyadic_quadratic_valuation_bound.canonical
  obtain ⟨t, M, hM, matrix_sequence_hom⟩ := exists_primitive_residue_multiple O l g
  obtain ⟨t', M', hM', h_arg_10647⟩ := exists_primitive_residue_multiple O l g⁻¹
  have m' : IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (I'.map (map O.subtype))) := ((st N O I').2.2.2.2.2.2 L O.subtype).2.2.2.2 n d a b dyadic_quadratic_valuation_bound
  have m : IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (I.map (map O.subtype))) := eq ▸ (com_124 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := bounded_relation_complexity_of_section_coordinate N n d a b e e' O L O.subtype I I' γ γ' (exists_polynomial_of_unit_derivative t g) can matrix_mul_left_cancel_of_injective m (by rw [move_substitution_eq_move exists_subst_hom_preserving_constant mv m', eq])
  obtain ⟨c₁, r'⟩ := bounded_relation_complexity_of_section_coordinate N n d a b e' e O L O.subtype I' I γ' γ (exists_polynomial_of_unit_derivative t' g⁻¹) matrix_mul_left_cancel_of_injective can m' (by
    rw [move_substitution_eq_move exists_subst_hom_preserving_constant mv m, eq, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  obtain ⟨h0, h1⟩ := h_loc_1047 N n d a b e e' L O I I' γ γ' M c₀ can matrix_mul_left_cancel_of_injective exists_polynomial_mobius_transform matrix_sequence_hom (hM ▸ r)
  have h2 := (h_loc_1047 N n d a b e' e L O I' I γ' γ M' c₁ matrix_mul_left_cancel_of_injective can (mm N n d a b O I' dyadic_quadratic_valuation_bound fl) h_arg_10647 (hM' ▸ r')).1
  have pr : (exists_polynomial_of_unit_derivative t' g⁻¹).val * (exists_polynomial_of_unit_derivative t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [exists_polynomial_of_unit_derivative, smul_smul, mul_comm]
  have la : O.valuation ((t' : L) * t) ≤ 1 := (O.valuation_le_one_iff _).2 <| by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := exi_109 st m l
  replace o : power_series_evaluation_condition I (φ.comp O.subtype) x := (((st N O I).2.2.2.2.2.2 L O.subtype).2.1 k φ x).1.1 (((st N L _).2.2.2.1 k φ x).1.1 o)
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  obtain ⟨def_101, f1, v1⟩ := r k φ x w o ⟨li, sp⟩
  obtain ⟨ist_100, f2, v2⟩ := r' k φ _ _ def_101 f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((exists_polynomial_of_unit_derivative t' g⁻¹).val.map φ).mulVec (((exists_polynomial_of_unit_derivative t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have le_mul_pow_succ_of_div_le := ((vb N n a e O k γ _ x w).2.2 b I can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e O k γ (φ.comp O.subtype) _ _).2.1 ist_100.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using le_mul_pow_succ_of_div_le)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  have q' := congrArg O.valuation (φ.injective q)
  rw [map_mul, map_pow] at q'
  have u := h1 a0 (((le_mul_of_one_le_left' h2).trans (q'.trans_le (pow_le_one' la b))).antisymm h0) dyadic_quadratic_valuation_bound
  have exists_uniform_adjoint_residual_bound : (M⁻¹).map O.subtype = (t : L)⁻¹ • (g⁻¹).val := left_inv_eq_right_inv (a := (exists_polynomial_of_unit_derivative t g).val)
    (by rw [← hM, ← Matrix.map_mul, M.nonsing_inv_mul u, Matrix.map_one _ (map_zero _) (map_one _)]) (exists_polynomial_of_unit_derivative t g).val_inv
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t : L)⁻¹ * (g⁻¹).val i j = M⁻¹ i j := (congrFun (congrFun exists_uniform_adjoint_residual_bound i) j).symm
  rw [e1, e2]
  exact ⟨(M i j).2, (M⁻¹ i j).2⟩

end ProjectiveVarieties_1.NumberFieldPolynomials_5
