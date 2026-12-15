import P.SharpConductorHypotheses_M17918
import P.ExistsValuationComparisonFamily_M15359
import P.ExistsRightInverseMinorBound_M10635
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.B extend_with_witnesses ValuedIntermediateField_2

theorem weighted_filtration_of_sharp_conductor : SharpConductorHypotheses → WeightedRingFiltration := by
  intro o N n d k R J _ _ _ _ _ _ G x y D ⟨hG, cont_diff_at_smul_fderiv_apply, e, γ, can⟩ ⟨ge, top⟩ fr
  have pt := on hG ge
  have z : ∀ j, aeval x (G j) = 0 := fun j => pt.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨ρ, Δ, h⟩ := prime_specialization_of_uniformizer pt.1 top fr.dual (M := fun j i => aeval x (pderiv i (G j))) (fun j => by
    have := congrArg (aeval x) (hG j).sum_X_mul_pderiv
    rw [map_nsmul, z, smul_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_X, mul_comm]).trans this) fun j a => (value_direct_sum_ge_log_card (D a) x (G j)).symm.trans (by rw [z, map_zero])
  have exi_136 : ∀ ι κ, aeval x (row_100 G ι κ) = ρ ι * Δ κ := fun ι κ => (AlgHom.map_det _ _).trans ((h κ).1 ι)
  have ch : ∀ (O : ValuationSubring R) l, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) → ∃ (S : Fin n → Fin N) (ι₀ : _) (κ : Fin (N - (n + 1)) → Fin N),
      (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) ∧ O.valuation (aeval ((x l)⁻¹ • x) (row_100 G ι₀ κ)) = 1 ∧ ∀ ι, O.valuation (aeval ((x l)⁻¹ • x) (row_100 G ι κ)) ≤ 1 ∧
        O.valuation (aeval ((x l)⁻¹ • x) (row_100 G ι κ)) = O.valuation (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) *
          O.valuation (ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D fun b => x (S b) / x l) := fun O l exists_invariant_of_bounded_degree analytic_at_of_local_condition m => by
    have ev : ∀ p : is_polynomial_map N k, ((eval₂ ((algebraMap k R).codRestrict O exists_invariant_of_bounded_degree) (fun j => ⟨_, m j⟩) p : O) : R) = aeval ((x l)⁻¹ • x) p := fun p =>
      (eval₂_comp_left O.subtype _ _ p).trans (congrArg (eval₂ (algebraMap k R) · p) (_root_.funext fun j => div_eq_inv_mul _ _))
    obtain ⟨S, ι₀, κ, -, u, c⟩ := o.finite_ring_of_reduction N n 0 0 e d k O J ((algebraMap k R).codRestrict O exists_invariant_of_bounded_degree) G γ l (fun j => ⟨_, m j⟩) hG can (Subtype.ext (div_self analytic_at_of_local_condition))
      fun j => Subtype.ext ((ev _).trans ((exists_polynomial_of_unit_derivative (hG j) _ x).trans (by rw [z, mul_zero]; rfl)))
    refine ⟨S, ι₀, κ, c, by rw [← ev]; exact (O.valuation_eq_one_iff _).1 u, fun ι => ⟨by rw [← ev]; exact O.valuation_le_one _, ?_⟩⟩
    obtain ⟨s, t⟩ := (h κ).2 l S analytic_at_of_local_condition c
    have a : aeval ((x l)⁻¹ • x) (row_100 G ι κ) = (x l)⁻¹ ^ ((N - (n + 1)) * (d - 1)) * aeval x (row_100 G ι κ) := aeval_smul_homogeneous_det (fun i j => (hG (ι i)).pderiv) _ x
    have b : O.valuation (Δ κ) = O.valuation (x l ^ (n + 1) * ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D fun b => x (S b) / x l) := by
      rw [ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound, t]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [a, exi_136, map_mul, map_mul, b, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (by rw [inv_pow]; ring)
  refine ⟨ρ, fun ι ι' κ => by rw [exi_136, exi_136, mul_left_comm], ?_, fun m g => ⟨fun hg O l ι exists_invariant_of_bounded_degree analytic_at_of_local_condition local_congruence_of_intertwining => ?_, fun hg O ⟨_, exists_invariant_of_bounded_degree⟩ => ?_⟩⟩
  · obtain ⟨ι, κ, p, -, q⟩ := cont_diff_at_smul_fderiv_apply R (algebraMap k R) x pt
    exact ⟨ι, fun r => q (by rw [← aeval_def, map_mul, exi_136, r, zero_mul, mul_zero])⟩
  · obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l exists_invariant_of_bounded_degree analytic_at_of_local_condition local_congruence_of_intertwining
    have h_loc_15331 : UniformBounds_1.OrthogonalTripotentDecomposition (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ exi_112 n) := by
      have := exists_valuation_comparison_family (exi_112 n) fr
      rwa [show y ∘ exi_112 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
    have q := o.intermediate_valuation_condition_60 N n d 0 m k k R J Empty Unit (algebraMap k R) G Empty.elim _ Fin.elim0 (fun _ => x) (D ∘ exi_112 n) g hG (fun _ => pt)
      (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w a => .inr ⟨(), a⟩))) h_loc_15331
      (g_of_lefschetz_and_symmetric_operators (exi_112 n) hg) O exists_invariant_of_bounded_degree (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι₀) (fun _ => κ) fun _ => ⟨c, analytic_at_of_local_condition, local_congruence_of_intertwining, u⟩
    have q' : O.valuation g ≤ O.valuation (ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D fun b => x (S b) / x l) ^ m :=
      q.trans_eq (congrArg (O.valuation · ^ m) (Matrix.det_submatrix_equiv_self (Equiv.punitProd (Fin n)) (Matrix.of fun a b => D a (x (S b) / x l))))
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    exact (mul_le_mul' q' le_rfl).trans (by rw [← mul_pow, mul_comm, ← (v ι).2]; exact pow_le_one' (v ι).1 m)
  · obtain ⟨l, analytic_at_of_local_condition, local_congruence_of_intertwining⟩ := exi_138 O pt.1
    obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l exists_invariant_of_bounded_degree analytic_at_of_local_condition local_congruence_of_intertwining
    have q := (O.valuation_le_one_iff _).2 (hg O l ι₀ exists_invariant_of_bounded_degree analytic_at_of_local_condition local_congruence_of_intertwining)
    refine ⟨fun b => x (S b) / x l, fun b => local_congruence_of_intertwining _, le_trans (le_of_eq ?_) (mul_le_mul' q le_rfl)⟩
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← (v ι₀).2, u, one_pow, mul_one]

end ProjectiveVarieties_1.C
