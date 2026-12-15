import P.BihomogeneousAtlasHypotheses_M32477
import P.EvalJacobianMinor_M66999

set_option autoImplicit false
open MvPolynomial IsLocalRing ProjectiveVarieties_1.W
namespace ProjectiveVarieties_1.D
theorem field_submodule_of_system_label : BihomogeneousAtlasHypotheses → system_label_condition → valuation_elimination_condition := by
  rintro o -
  have lw := o.exists_bihomogeneous_coordinates
  obtain ⟨c, cc, h⟩ := o.field_condition_of_witt_action
  refine ⟨c, cc, fun σ => ⟨(h σ).1, fun N n d a b K _ _ O I s m cont_diff_at_smul_fderiv_apply q G hG => ?_⟩⟩
  have key : ∀ (k : Type) [Field k] (φ : O →+* k) x, power_series_evaluation_condition (gen G) φ x → power_series_evaluation_condition (I.comap (map O.subtype)) φ x ∧
      ∃ (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), eval₂ φ x (row_100 G ι κ) ≠ 0 := by
    intro k _ φ x hx
    obtain ⟨L, _, extension_set_of_finset, _, O', f, y, hf, hy⟩ := polynomial_differential_condition_11.exists_alg_closed_valuation_extension O φ x
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    have h_loc_6023 : exists_nsmul_mem_lattice_span I = I := by
      have e : I = exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
      exact ((congrArg exists_nsmul_mem_lattice_span e).trans (o.sat N K _).2.1).trans e.symm
    have m' : IntegralProjectiveFamily n d a b (I.map (map (algebraMap K L))) := by
      have := ((o.sat N K I).2.2.2.2.2.2 L (algebraMap K L)).2.2.2.2 n d a b m
      rwa [(o.field N K L I).2.1, h_loc_6023] at this
    have cl := (o.closure N K L O O' f I hf).2
    have r := (h σ).2 N n d a b L O' _ s m' (by rw [cl]; exact ((lw N n O _).2 cont_diff_at_smul_fderiv_apply).2.1 O' f) extension_set_of_finset y
    rw [cl] at r
    have ev : ∀ g, eval₂ (residue O') y (map f g) = 0 ↔ eval₂ φ x g = 0 := fun g => by rw [eval₂_map]; exact hy g
    have exists_valuation_comparison_family : ∀ g ∈ (I.comap (map O.subtype)).map (map f), g.IsHomogeneous (c σ) → ∃ u : Fin q → O', ∑ j, u j • map f (G j) = g := fun g hg d' =>
      polynomial_differential_condition_11.filtered_piece_le_homogeneous_image f (fun p hp => (hG _).2 ⟨by
        rw [Ideal.mem_comap, ← polynomial_differential_condition_11.homogeneous_component_map]
        exact ((lw N n K I).1 d a b m).2.1 _ hp _, homogeneousComponent_isHomogeneous ..⟩) hg d'
    have frame_residual : y ≠ 0 := fun e => hx.1 (funext fun i => by
      have := hy (X i)
      rw [eval₂_X, eval₂_X, e] at this
      exact this.1 rfl)
    obtain ⟨on, G', κ, hG', exi_136⟩ := r frame_residual fun g hg d' => by
      obtain ⟨u, rfl⟩ := exists_valuation_comparison_family g hg d'
      rw [eval₂_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_eq_C_mul, eval₂_mul, (ev _).2 (hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)), mul_zero]
    refine ⟨⟨hx.1, fun g hg => (ev g).1 (on.2 _ (Ideal.mem_map_of_mem _ hg))⟩, ?_⟩
    choose u hu using fun j => exists_valuation_comparison_family _ (hG' j).1 (hG' j).2
    obtain ⟨ι, hι⟩ := polynomial_differential_condition_11.exists_complementary_rank_minor (fun i l => residue O' (u i l)) (fun l j => eval₂ ((residue O').comp f) y (pderiv (κ j) (G l))) fun e => exi_136 (by
      refine (polynomial_differential_condition_11.eval_jacobian_minor (residue O') y G' id κ).trans (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) e)
      rw [Matrix.of_apply, Matrix.of_apply, id, ← hu i]
      exact polynomial_differential_condition_11.eval2_pderiv_sum_smul_map f (residue O') y (u i) G (κ j))
    exact ⟨ι, κ, fun e => hι ((polynomial_differential_condition_11.eval_jacobian_minor ((residue O').comp f) y G ι κ).symm.trans ((hy (row_100 G ι κ)).2 e))⟩
  exact ⟨fun k _ φ x hx => (key k φ x hx).2, fun k _ _ x hx => (key k _ x hx).1⟩

end ProjectiveVarieties_1.D
