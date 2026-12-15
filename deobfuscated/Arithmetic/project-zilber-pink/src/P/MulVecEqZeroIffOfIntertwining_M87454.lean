import P.ExistsLimitPolynomialSystem_M02621
import P.AnalyticLocalSection_M91625
import P.LieNormBound_M15518
import P.HomIntertwinesAd_M13423
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
open finite_scale_index finite_scale_index.L Matrix Module
open finite_scale_index.Top.U hiding WeightedIrreducibilityBounds
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {D H H' : IsHypersurfacePresentation}

theorem eq_zero_of_ad_annihilated {x : complex_coordinate_condition H.n ℚ} (h : ∀ a, ad H.L ℚ a *ᵥ x = 0) : x = 0 :=
  eq_zero_of_ad_eq_zero H.mem (ext_iff_mulVec.2 fun a => by rw [ad_mul_vec_eq_neg_swap, h, neg_zero, zero_mulVec])
theorem mul_vec_eq_zero_iff_of_intertwining {ι π ι' π'} (s : Top.U.WeightedIrreducibilityBounds D.L H.L ι π) (s' : Top.U.WeightedIrreducibilityBounds D.L H'.L ι' π') (p : valuative_differential_condition H) (p' : valuative_differential_condition H') (z : π * ι' ≠ 0)
    (x : complex_coordinate_condition D.n ℚ) :
    π *ᵥ x = 0 ↔ π' *ᵥ x = 0 := by
  have k : ∀ a x, ad H.L ℚ ((π * ι') *ᵥ a) *ᵥ π *ᵥ x = (π * ι') *ᵥ ad H'.L ℚ a *ᵥ π' *ᵥ x := fun a x => by
    rw [← mulVec_mulVec a, mulVec_mulVec x, ← s.proj_comp_smul_add, s'.inc]; simp only [← mulVec_mulVec]
  replace z : (π * ι').mulVecLin ≠ 0 := fun e => z (toLin'.map_eq_zero_iff.1 e)
  have i := (p'.2 (LinearMap.ker (π * ι').mulVecLin) fun a y q => show (π * ι') *ᵥ _ = 0 by
    rw [← s'.wei_100 y, ← k, mulVec_mulVec y, show (π * ι') *ᵥ y = 0 from q, mulVec_zero]).resolve_right (mt LinearMap.ker_eq_top.1 z)
  have j := (p.2 (LinearMap.range (π * ι').mulVecLin) (by
    rintro a _ ⟨y, rfl⟩
    rw [ad_mul_vec_eq_neg_swap, ← s.wei_100 a]
    exact neg_mem ⟨_, (k y _).symm⟩)).resolve_left (mt LinearMap.range_eq_bot.1 z)
  refine ⟨fun e => eq_zero_of_ad_annihilated fun a => LinearMap.ker_eq_bot'.1 i _ ((k a x).symm.trans (by rw [e, mulVec_zero])), fun e => eq_zero_of_ad_annihilated fun a => ?_⟩
  obtain ⟨a, rfl⟩ := LinearMap.range_eq_top.1 j a
  exact (k a x).trans (by rw [e, mulVec_zero, mulVec_zero])
theorem prime_ideal_criterion_of_residue_generator {ι π p} (s : Top.U.WeightedIrreducibilityBounds D.L H.L ι π) (e : exists_positive_trace_ratio π *ᵥ D.y₀ = H.y₀) (a : Lie.Isn_100 H'.L) (y : H'.y₀ ≠ 0) (h : D.Hom H' p)
    (r : p.rank = H'.n) (k : ∀ x, π *ᵥ x = 0 ↔ p *ᵥ x = 0) : valuative_differential_condition H := by
  have q : ∀ x, p *ᵥ ι *ᵥ π *ᵥ x = p *ᵥ x := fun x => sub_eq_zero.1 (mulVec_sub p _ _ ▸ (k _).1 (by rw [mulVec_sub, s.wei_100, sub_self]))
  have i : ∀ u v, p *ᵥ ι *ᵥ u = p *ᵥ ι *ᵥ v → u = v := fun u v t => by
    simpa only [mulVec_sub, s.wei_100, sub_eq_zero] using (k (ι *ᵥ u - ι *ᵥ v)).2 (by rw [mulVec_sub, t, sub_self])
  have o := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range p.mulVecLin) (r.trans (finrank_fin_fun ℚ).symm))
  refine ⟨fun z => y ?_, fun V v => (a.2 (V.map (p.mulVecLin ∘ₗ ι.mulVecLin)) ?_).imp (fun t => bot_unique fun x m => i x 0 ?_)
    fun t => top_unique fun x _ => ?_⟩
  · have m : exists_positive_trace_ratio p *ᵥ D.y₀ ∈ H'.X := h.2 _ (mem_connectedComponentIn D.mem)
    rw [show p = p * (ι * π) from ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, ← mulVec_mulVec, q], matrix_transform_mul_1, matrix_transform_mul_1, ← mulVec_mulVec,
      ← mulVec_mulVec, e, z, mulVec_zero, mulVec_zero] at m
    exact eq_zero_of_basepoint_zero (D := ⟨_, H'.L, 0, mem_homogeneous_system_1 m⟩) lie_norm_bound rfl ((orbit_eq_of_mem m).ge (mem_connectedComponentIn H'.mem))
  · rintro x _ ⟨u, m, rfl⟩
    obtain ⟨x, rfl⟩ := o x
    refine ⟨_, v (π *ᵥ x) u m, show p *ᵥ ι *ᵥ _ = ad H'.L ℚ (p *ᵥ x) *ᵥ p *ᵥ ι *ᵥ u from ?_⟩
    rw [mulVec_mulVec u ι, ← s.definable_formula_forall_of_reindex, mulVec_mulVec (ι *ᵥ u), ← h.1, ← mulVec_mulVec, ← mulVec_mulVec]
  · rw [mulVec_zero, mulVec_zero]; exact t.le ⟨x, m, rfl⟩
  · obtain ⟨u, m, w⟩ := t.ge (Submodule.mem_top (x := p *ᵥ ι *ᵥ x))
    exact i u x w ▸ m
theorem exists_hypersurface_presentation (P : ∀ E : IsHypersurfacePresentation, Matrix (Fin D.n) (Fin E.n) ℚ → Matrix (Fin E.n) (Fin D.n) ℚ → Prop) (derivation_residue_set : ∀ (H : IsHypersurfacePresentation) ι π, Top.U.WeightedIrreducibilityBounds D.L H.L ι π →
    exists_positive_trace_ratio π *ᵥ D.y₀ = H.y₀ → ∃ (H' : IsHypersurfacePresentation) (ι' : _) (π' : _), Top.U.WeightedIrreducibilityBounds D.L H'.L ι' π' ∧ exists_positive_trace_ratio π' *ᵥ D.y₀ = H'.y₀ ∧ P H' ι' π' ∧
      ∀ x, π' *ᵥ x = 0 ↔ π *ᵥ x = 0) : ∃ m ≤ D.n, ∃ (E : Fin m → IsHypersurfacePresentation) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
    (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, P (E j) (ι j) (π j) ∧ valuative_differential_condition (E j) ∧ D.Hom (E j) (π j) ∧ π j * ι j = 1 ∧
      ∀ i, i ≠ j → π i * ι j = 0) ∧ (∀ y ∈ D.X, ∑ j, aeval_eq_zero_iff_of_prime_relation (ι j * π j) y = y) ∧
        ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0 := by
  obtain ⟨m, E₀, p, p1, p2⟩ := exists_approx_of_decomposition_invariant lie_norm_bound D
  obtain ⟨k, ⟨w⟩⟩ := Finite.exists_equiv_fin (Set.range fun j => LinearMap.ker (p j).mulVecLin)
  have : ∀ j, ∃ (E : IsHypersurfacePresentation) (ι : _) (π : _), Top.U.WeightedIrreducibilityBounds D.L E.L ι π ∧ exists_positive_trace_ratio π *ᵥ D.y₀ = E.y₀ ∧ P E ι π ∧
      valuative_differential_condition E ∧ ∀ x, π *ᵥ x = 0 ↔ x ∈ (w.symm j).1 := fun j => by
    obtain ⟨_, j, rfl⟩ := w.symm j
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := p1 j
    have i : is_lie_invariant D (LinearMap.ker (p j).mulVecLin) := fun x y q => show p j *ᵥ _ = 0 by
      rw [mulVec_mulVec, a3.1, ← mulVec_mulVec, show p j *ᵥ y = 0 from q, mulVec_zero]
    obtain ⟨U, i', c⟩ := i.tendsto_of_completion_fixed
    obtain ⟨H, ι, π, s, e, -, c1, c2, -⟩ := i'.exists_limit_polynomial_system i c.symm
    obtain ⟨H', ι', π', s', e', z, q⟩ := derivation_residue_set H ι π s e
    replace q : ∀ x, π' *ᵥ x = 0 ↔ p j *ᵥ x = 0 := fun x => (q x).trans ⟨fun t => by
      obtain ⟨v, a, u, b, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
      rw [mulVec_add, c2 v a, zero_add] at t
      rw [← c1 u b, t, mulVec_zero, add_zero]; exact a, c2 x⟩
    exact ⟨H', ι', π', s', e', z, prime_ideal_criterion_of_residue_generator s' e' a1 a2 a3 le_one_sub_inv_mul q, q⟩
  choose E ι π s e z t q using this
  have o : ∀ j i, i ≠ j → π i * ι j = 0 := fun j i n => by_contra fun a => n (w.symm.injective (Subtype.ext (Submodule.ext fun x =>
    (q i x).symm.trans ((mul_vec_eq_zero_iff_of_intertwining (s i) (s j) (t i) (t j) a x).trans (q j x)))))
  have σ : ∀ i (v : ∀ j, complex_coordinate_condition (E j).n ℚ), π i *ᵥ ∑ j, ι j *ᵥ v j = v i := fun i v => by
    rw [mulVec_sum, Finset.sum_eq_single i (fun j _ n => by rw [mulVec_mulVec, o j i n.symm, zero_mulVec]) (by simp), (s i).wei_100]
  have u : ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0 := fun x a => p2 x fun j => by
    simpa using (q (w ⟨_, j, rfl⟩) x).1 (a _)
  refine ⟨k, ?_, E, π, ι, fun j => ⟨z j, t j,
    (s j).hom (e j), (s j).one, o j⟩, fun y a => (sub_eq_zero.1 (eq_zero_of_ad_eq_zero D.mem (ext_of_mulVec_single fun i => ?_))).symm, u⟩
  · simpa using (Fintype.linearIndependent_iff.2 fun c a i => by
      obtain ⟨l, -⟩ := Function.ne_iff.1 (t i).1
      simpa [mulVec_smul, a] using (congrFun (σ i fun j => c j • 1) l).symm :
        LinearIndependent ℚ fun j => ι j *ᵥ (1 : complex_coordinate_condition (E j).n ℚ)).fintype_card_le_finrank
  have := u (Pi.single i 1 - ∑ j, ι j *ᵥ π j *ᵥ Pi.single i 1) (fun j => by rw [mulVec_sub, σ, sub_self]) y a
  rw [show cartier_operator_of_perfect_field (Pi.single i 1 - ∑ j, ι j *ᵥ π j *ᵥ Pi.single i 1) = Pi.single i 1 - ∑ j, minpoly_eq_of_monic_irreducible ℝ (ι j) *ᵥ minpoly_eq_of_monic_irreducible ℝ (π j) *ᵥ Pi.single i 1 from
    funext fun l => by simp [cartier_operator_of_perfect_field, minpoly_eq_of_monic_irreducible, mulVec, dotProduct, Pi.single_apply, apply_ite], mulVec_sub, mulVec_sum] at this
  rw [ad_sub_1, ad_sum_1, sub_mulVec, sum_mulVec, zero_mulVec, ← this]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [show aeval_eq_zero_iff_of_prime_relation (ι j * π j) y = minpoly_eq_of_monic_irreducible ℝ (ι j) *ᵥ minpoly_eq_of_monic_irreducible ℝ (π j) *ᵥ y by rw [mulVec_mulVec, ← map_rational_matrix_mul_1]; rfl, ((s j).derivation_valuation_bound_mono ℝ).inc,
    ← ((s j).derivation_valuation_bound_mono ℝ).definable_formula_forall_of_reindex, ← mulVec_mulVec, ← mulVec_mulVec]

end PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
