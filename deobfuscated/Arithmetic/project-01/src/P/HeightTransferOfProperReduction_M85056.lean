import P.MatrixSplittingConditions_M91512
import P.ExistsSubstHomPreservingConstant_M33263
set_option autoImplicit false

open MvPolynomial
namespace ProjectiveVarieties_1.F
theorem PrimeCenteredValuations.thi_100 {N n : ℕ} {K : Type} [Field K] {I : Ideal (is_polynomial_map N K)} (h : ShafarevichVarieties_2.FiberwisePrimePresentation n I) (s : exists_nsmul_mem_lattice_span I = I) : I.IsPrime ∧ ∀ l, X l ∉ I := by
  obtain ⟨P, p, m, z⟩ := h.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (is_polynomial_map N K) from RingHom.ext map_id, Ideal.map_id] at m
  obtain rfl : P = I := (Ideal.ext m).trans s
  exact ⟨p, fun l u => X_ne_zero l (z _ u (isHomogeneous_X K l))⟩
theorem height_transfer_of_proper_reduction : ProperReductionHypotheses → HeightTransfer_1 := by
  intro o N n K _ _ O π I _ _ cont_diff_at_smul_fderiv_apply st _ h_loc_13420 g group_action_of_lie_data k _ φ x x0 hx
  choose e f hf h using group_action_of_lie_data.2
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin N) (Fin N) O, γ.map O.subtype = g.val := ⟨fun i j => ⟨_, group_action_of_lie_data.1 i j⟩, rfl⟩
  obtain ⟨-, m, -, s, -⟩ := o.move N K I g
  have _i := (PrimeCenteredValuations.thi_100 (((o.exists_bihomogeneous_coordinates N n K I).2 cont_diff_at_smul_fderiv_apply).1 g) (s.trans (congrArg (move g) st))).1
  have c : ∀ p, map O.subtype (SmoothHypersurfaces_1.subst γ p) = SmoothHypersurfaces_1.subst g.val (map O.subtype p) := fun p => by rw [← hγ]; exact ((o.subst N O p).2.2.2.2.2.1 K O.subtype).1 γ
  refine PrimeCenteredValuations.prime_specialization_of_uniformizer (J := I.comap (map O.subtype)) γ e f hf (fun p => by rw [Ideal.mem_comap, Ideal.mem_comap, c, m]) (fun i l => ?_)
    (fun l u => (PrimeCenteredValuations.thi_100 cont_diff_at_smul_fderiv_apply st).2 l (by rwa [Ideal.mem_comap, map_X] at u)) φ x0 hx (h_loc_13420 k φ _)
  have q := (m _).2 (h i l)
  have u : SmoothHypersurfaces_1.subst g.val (∑ j, C ((g⁻¹).val i j) * X j) = X i := by
    rw [show (∑ j, C ((g⁻¹).val i j) * X j : is_polynomial_map N K) = SmoothHypersurfaces_1.subst (g⁻¹).val (X i) by rw [SmoothHypersurfaces_1.subst, aeval_X], (o.subst N K _).2.1, Units.inv_mul, (o.subst N K _).1]
  rw [SmoothHypersurfaces_1.subst, map_sub, map_mul, map_pow, show aeval _ (∑ j, C ((g⁻¹).val i j) * X j) = X i from u] at q
  rw [Ideal.mem_comap, map_sub, map_mul, map_pow, c, c, map_X, map_X]
  exact q
end ProjectiveVarieties_1.F
