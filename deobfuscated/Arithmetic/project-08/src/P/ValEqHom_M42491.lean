module
public import P.StandardMonomialFamily_M01572

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section place_condition_over_number_fields
variable {F L : Type} [Field F] [Field L]

private lemma val_eq_hom (z : FieldValuedPoint L F) (a : z.A) : z.val (a : L) = z.φ a := by
  simp [FieldValuedPoint.val]

private lemma value_sum_mul (z : FieldValuedPoint L F) {ι : Type} [Fintype ι] (f g : ι → L)
    (hf : ∀ b, f b ∈ z.A) (hg : ∀ b, g b ∈ z.A) :
    (∑ b, f b * g b) ∈ z.A ∧ z.val (∑ b, f b * g b) = ∑ b, z.val (f b) * z.val (g b) := by
  have h : ∑ b, f b * g b = ((∑ b, (⟨f b, hf b⟩ : z.A) * ⟨g b, hg b⟩ : z.A) : L) := by
    simp
  rw [h, val_eq_hom, map_sum]
  refine ⟨SetLike.coe_mem _, Finset.sum_congr rfl fun b _ => ?_⟩
  rw [map_mul, ← val_eq_hom z, ← val_eq_hom z]

private lemma det_nonzero_after_specialization (z : FieldValuedPoint L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A)
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι L) (hV : ∀ a b, V a b ∈ z.A)
    (dif_105 : (V.map z.val).det ≠ 0) (a b : ι) :
    V⁻¹ a b ∈ z.A ∧ z.val (V⁻¹ a b) = (V.map z.val)⁻¹ a b := by
  let sub_mem_iff_valuation_lt : Matrix ι ι z.A := Matrix.of fun a b => ⟨V a b, hV a b⟩
  have hVs : V = sub_mem_iff_valuation_lt.map (fun a : z.A => (a : L)) := by ext; rfl
  have hW : V.map z.val = sub_mem_iff_valuation_lt.map z.φ := by
    ext c e
    exact val_eq_hom z ⟨V c e, hV c e⟩
  have h_loc_24057 : (sub_mem_iff_valuation_lt.map z.φ).det = z.φ sub_mem_iff_valuation_lt.det := (RingHom.map_det z.φ sub_mem_iff_valuation_lt).symm
  have h_loc_13837 : (sub_mem_iff_valuation_lt.map z.φ).adjugate = sub_mem_iff_valuation_lt.adjugate.map z.φ :=
    (RingHom.map_adjugate z.φ sub_mem_iff_valuation_lt).symm
  have h_loc_17553 : V.det = (sub_mem_iff_valuation_lt.det : L) := by
    rw [hVs]
    exact (RingHom.map_det z.A.subtype sub_mem_iff_valuation_lt).symm
  have h_loc_13625 : V.adjugate = sub_mem_iff_valuation_lt.adjugate.map (fun a : z.A => (a : L)) := by
    rw [hVs]
    exact (RingHom.map_adjugate z.A.subtype sub_mem_iff_valuation_lt).symm
  have hd : z.φ sub_mem_iff_valuation_lt.det ≠ 0 := by rwa [hW, h_loc_24057] at dif_105
  have has_matrix_derivative_at_ratio : (sub_mem_iff_valuation_lt.det : L) ≠ 0 := fun h =>
    hd (by rw [show sub_mem_iff_valuation_lt.det = 0 from Subtype.ext h, map_zero])
  have hmem : (sub_mem_iff_valuation_lt.det : L)⁻¹ ∈ z.A := hinv _ sub_mem_iff_valuation_lt.det.2 (by rwa [val_eq_hom])
  let e : z.A := ⟨(sub_mem_iff_valuation_lt.det : L)⁻¹, hmem⟩
  have he : z.φ e = (z.φ sub_mem_iff_valuation_lt.det)⁻¹ := by
    have h1 : e * sub_mem_iff_valuation_lt.det = 1 := Subtype.ext (by simp [e, has_matrix_derivative_at_ratio])
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h1, map_one])
  have hentry : V⁻¹ a b = ((e * sub_mem_iff_valuation_lt.adjugate a b : z.A) : L) := by
    rw [Matrix.inv_def, Matrix.smul_apply, h_loc_17553, h_loc_13625, Matrix.map_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
    rfl
  refine ⟨hentry ▸ SetLike.coe_mem _, ?_⟩
  rw [hentry, val_eq_hom, map_mul, he, hW, Matrix.inv_def, h_loc_24057, h_loc_13837, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']

private def basis_of_det_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) : Basis ι F (ι → F) :=
  Basis.ofEquivFun (LinearEquiv.ofLinearMap (Matrix.toLin' W⁻¹) (Matrix.toLin' W)
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one]))

private lemma column_basis_apply {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (b : ι) : basis_of_det_ne_zero W hW b = fun a => W a b := by
  ext a
  simp [basis_of_det_ne_zero, Basis.coe_ofEquivFun, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma matrix_basis_repr_eq_inverse_sum {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (u : ι → F) (a : ι) :
    (basis_of_det_ne_zero W hW).repr u a = ∑ b, W⁻¹ a b * u b := by
  simp [basis_of_det_ne_zero, Basis.ofEquivFun_repr_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]

end place_condition_over_number_fields

theorem number_field_matrix_bound_11 : place_condition_over_number_fields := by
  intro _ F K _ _ _ _ 𝓑 y H q M _ _ P j x z hx hz dif_105
  classical
  set W : Matrix 𝓑.sta_100 𝓑.sta_100 F := Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)
  let V : Matrix 𝓑.sta_100 𝓑.sta_100 P.L := Matrix.of fun b c => exi_110 P (.inr (j c)) b
  have hs : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem ((hx i).2.2 _ (Or.inl rfl)).1 _)
      ((hx i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have weierstrass_root_parameters : ∀ i b,
      exi_110 P (.inr i) b ∈ z.A ∧ z.val (exi_110 P (.inr i) b) = value_1 (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) (𝓑.s b) (hs i b)
  have hVW : V.map z.val = W := by
    ext b c
    exact (weierstrass_root_parameters _ _).2
  have hinv := det_nonzero_after_specialization z hz.inv V (fun b c => (weierstrass_root_parameters _ _).1) (by rwa [hVW])
  rw [hVW] at hinv
  refine ⟨basis_of_det_ne_zero W dif_105, fun b => column_basis_apply W dif_105 b, fun a b => ?_,
    fun a i => ?_⟩
  · refine ⟨(hinv a b).1, ?_⟩
    rw [matrix_basis_repr_eq_inverse_sum]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hinv a b).2
  · have h := value_sum_mul z (fun b => complex_matrix_coefficient P j a b) (fun b => exi_110 P (.inr i) b)
      (fun b => (hinv a b).1) (fun b => (weierstrass_root_parameters i b).1)
    refine ⟨h.1, ?_⟩
    rw [dual_number_eval_1, h.2, matrix_basis_repr_eq_inverse_sum]
    exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hinv a b).2 (weierstrass_root_parameters i b).2

end Corollaries_1.Curves_1
