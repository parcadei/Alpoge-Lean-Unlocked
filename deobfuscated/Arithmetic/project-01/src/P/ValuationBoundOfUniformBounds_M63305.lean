import P.UniformHypersurfaceHypotheses_M11232
import P.NumberFieldCoordinateConditions_M69038
import P.IsIntegralOfPrimeLocalTests_M05169

set_option autoImplicit false
namespace ProjectiveVarieties_1.K.IntermediateFieldPolynomialMap
open UniformBounds_1 UniformBounds_1.DedekindValuations_3
open MvPolynomial IntermediateField Set ideal_tuple_condition

theorem valuation_bound_of_uniform_bounds (exists_uniform_valuation_bound_of_is_algebraic : UniformBounds_1.differential_span_height_comparison) (un : UniformBounds_1.theta_integrality_condition) (exists_unique_adic_variable_lift : UniformBounds_1.differential_measure_bound_by_function) : ProjectiveVarieties_1.K.absolute_value_extension_condition_35 := by
  intro k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D₀ pair_eq_code_of_equality tb exists_valuation_comparison_family ge O o d n L _ _ _ _ ι P T
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have := fg_top_iff.1 pair_eq_code_of_equality
  have := fg_top_iff.1 exists_valuation_comparison_family.fg
  obtain ⟨-, -, -, p1, p2, -⟩ := exists_uniform_valuation_bound_of_is_algebraic.2 Ω R exists_valuation_comparison_family.fg ge L (Fin (n + 1)) ι P
  have h_loc_2271 : IsTranscendenceBasis k (Z t y ι) := by
    have := (tb.sumElim_comp (p1 κ y exists_valuation_comparison_family.tb)).comp_equiv (Equiv.sumComm τ _)
    have e : Z t y ι = Sum.elim (fun p : Fin (n + 1) × κ => ι p.1 (y p.2)) (algebraMap Ω L ∘ t) ∘ Equiv.sumComm τ (Fin (n + 1) × κ) := funext fun x => by cases x <;> rfl
    rw [e]
    exact this
  have log_104 : ∀ i x, Z t y ι (Sum.map id (Prod.mk i) x) = (ι i).restrictScalars k (Sum.elim (algebraMap Ω R ∘ t) y x) := fun i x => by
    cases x
    exacts [((ι i).commutes _).symm, rfl]
  obtain ⟨⟨h, h1, h2, h3⟩, mem_subfield_of_algebraic_sequence⟩ := un k R (fg_top_iff.2 (Algebra.EssFiniteType.comp k Ω R)) _ O _ _ d
  refine ⟨fun A _ f H => ?_, fun u W w D F a => ?_⟩
  · obtain ⟨B, _, Φ, M, s, j, s1, s2⟩ := exists_ring_model_of_product_independence ι p2
    have := tendsto_of_flat_valuation_transfer (ι := fun i => (ι i).restrictScalars k) (e := fun i => Sum.map id (Prod.mk i)) (o' := .inl o) (φ := Sum.map id Prod.snd) (s := fun i => s i) (x := ∑ a, ∏ i, s i (f a i))
      (ρ := eval₂Hom ((s 0).comp (algebraMap k R)) (Sum.elim (fun a => s 0 (algebraMap Ω R (t a))) fun p => s p.1 (y p.2))) d.1 h_loc_2271.1 (gaussian_twist_jet d.2.1 d.2.2) (fun _ => rfl) log_104
      (fun _ x => by cases x <;> rfl) j s1 s2
      (fun Q => (map_eval₂Hom _ _ Φ Q).trans (eval₂Hom_congr (RingHom.ext fun c => (s1 0 _).trans (((ι 0).restrictScalars k).commutes c))
        (funext fun x => by cases x; exacts [(s1 0 _).trans ((ι 0).commutes _), s1 _ _]) rfl))
      (fun Q => (map_eval₂Hom _ _ M Q).trans (eval₂Hom_congr (RingHom.ext fun c => s2 0 _) (funext fun x => by cases x; exacts [s2 0 _, s2 _ _]) rfl))
      h1 h2 (fun V g => h3 V ⟨d.1, g.1, fun Q a b => g.2 Q (faithful_killing_representation a b)⟩)
      (sum_mem fun a _ => prod_mem fun i _ => Subring.subset_closure (mem_iUnion_of_mem i (mem_range_self (f := s i) _))) fun W g c => by
        simp only [map_sum, map_prod, s1]
        exact H W ⟨⟨h_loc_2271, g.1, fun Q a b => g.2 Q (faithful_killing_representation a b)⟩, c⟩
    simpa only [map_sum, map_prod, s2] using this
  obtain ⟨θ, χ, sum_vanishes_iff_on_uniqueness_sets, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := mem_subfield_of_algebraic_sequence u
  refine fun z _ => tow (k := k) (S := range (Z t y ι)) (θ := fun i => ι i θ) (p := fun z => z ∈ W → D a z ∈ W)
    (fun z m => (gaussian_twist_jet w.1.2.1 w.1.2.2).aev_100 (h_loc_2271.1.ne_zero _) (D a) (fun j => by rw [F.dual]; split_ifs; exacts [one_mem _, zero_mem _]) m) (fun i E l b => ?_) z
    (all 0 P.1 sum_vanishes_iff_on_uniqueness_sets (fun i x => subset_adjoin _ _ (.inl ⟨_, log_104 i x⟩)) (fun i => subset_adjoin _ _ (.inr ⟨i, rfl⟩)) z)
  have le : adjoin k (range (Sum.elim (algebraMap Ω R ∘ t) y)) ≤ E.comap ((ι i).restrictScalars k) := adjoin_le_iff.2 (range_subset_iff.2 fun x => l (subset_adjoin _ _ ⟨_, log_104 i x⟩))
  let g : adjoin k (range (Sum.elim (algebraMap Ω R ∘ t) y)) →+* E := ((ι i : R →+* L).comp (algebraMap _ R)).codRestrict E fun x => le x.2
  have ev : ∀ q, Polynomial.aeval (ι i θ) (Polynomial.map g q) = ι i (Polynomial.aeval θ q) := fun q =>
    (Polynomial.eval₂_map g (algebraMap E L) _).trans (Polynomial.hom_eval₂ q (algebraMap _ R) (ι i : R →+* L) θ).symm
  rw [← w.2 i] at curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
  exact exists_unique_adic_variable_lift E L W (ι i θ) (χ.map g) ((D a).restrictScalars ℤ) ⟨c1.map g, by rw [ev, c2, map_zero], fun m => by rw [Polynomial.coeff_map]; exact curve_point_vanishing_of_fiber_hypotheses m, by
    rw [Polynomial.derivative_map, ev]
    exact (power_series_map_of_derivations W (ι i : R →+* L)).eq_one_iff_eq_one.1 integer_ring_criterion_of_saturation⟩ (by rintro _ ⟨x, rfl⟩; exact b x x.2)

end ProjectiveVarieties_1.K.IntermediateFieldPolynomialMap

theorem ProjectiveVarieties_1.K.projective_valuation_of_uniform_hypersurfaces : ProjectiveVarieties_1.K.UniformHypersurfaceHypotheses → ProjectiveVarieties_1.K.absolute_value_extension_condition_35 := fun o => ProjectiveVarieties_1.K.IntermediateFieldPolynomialMap.valuation_bound_of_uniform_bounds o.pow o.derivation_of_leibniz_1 o.eta
