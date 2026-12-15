import P.ArithmeticGrowthOfAuxiliaryBounds_M40018
set_option autoImplicit false

noncomputable section
open estimate_le_of_index_le.ConvexCoordinateChart
namespace SmoothHypersurfaces_1.EffectiveForm_1
namespace RecursiveMeasure
def analytic_jet_coordinates (n d N : ℕ) (t : ℕ → ℂ) (i : FiniteRelationWitnesses n d N) : ℂ := t (period_endomorphism_algebra.cd i)
def Q (E : ℕ → ℕ) (n d N : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := 3 ≤ d → operator_compatibility (analytic_jet_coordinates n d N t) → bounded_parameters_after_invertible_substitution (E b) b (weighted_eval_linear (analytic_jet_coordinates n d N t)) (analytic_jet_coordinates n d N t)
theorem not_countable_image_ball {Γ : BoundedCoefficientFamily} {k : Γ.α → ℕ} {g : ℕ → ℕ} (hg : Primrec g) (h : GeometricallyPrimeLinearPresentation Γ k) : GeometricallyPrimeLinearPresentation Γ fun a => g (k a) := h.elim fun f h => ⟨fun e => g (f e), hg.comp h.1, fun a => congrArg g (h.2 a)⟩
theorem pm {a b a' b' : ℕ} (h : a ≤ a') (k : b ≤ b') : a.pair b ≤ a'.pair b' :=
  (h.eq_or_lt.elim (fun e => (congrArg (Nat.pair · b) e).le) fun l => (Nat.pair_lt_pair_left b l).le).trans (k.eq_or_lt.elim (fun e => (congrArg a'.pair e).le) fun l => (Nat.pair_lt_pair_right a' l).le)
theorem definable_of_prime_presentations (K : NormalLevelSubgroup) (m : laurent_arithmetic_geometry_condition) (exists_extension_matrix_data : weighted_eval_and_operator_definability) (admissible_weight_valuation_bound_1 : definable_polynomial_specialization_bound) {E : ℕ → ℕ} (hE : Primrec E) (Γ : BoundedCoefficientFamily) {n d N b : Γ.α → ℕ} (hn : GeometricallyPrimeLinearPresentation Γ n) (hd : GeometricallyPrimeLinearPresentation Γ d) (hN : GeometricallyPrimeLinearPresentation Γ N) (hb : GeometricallyPrimeLinearPresentation Γ b) :
    DefinableFormula Γ fun a => Q E (n a) (d a) (N a) (Γ.arr a) (b a) := by
  have i := (K.mor Γ fun a => FiniteRelationWitnesses (n a) (d a) (N a)).2.2.2.1
  have v := K.homogeneous_term_weight.2.2.1 (Γ.reindex_sigma_of_admissible fun a => FiniteRelationWitnesses (n a) (d a) (N a)) (fun z => period_endomorphism_algebra.cd z.2) i
  obtain ⟨t, p, u⟩ := exists_extension_matrix_data Γ n d N (fun a => analytic_jet_coordinates (n a) (d a) (N a) (Γ.arr a)) hn hd hN v
  have f := admissible_weight_valuation_bound_1 Γ (fun a => FiniteRelationWitnesses (n a) (d a) (N a)) t (fun a => E (b a)) b n (fun a => analytic_jet_coordinates (n a) (d a) (N a) (Γ.arr a)) _ (not_countable_image_ball hE hb) hb hn v p
  have l := K.derivation_pairing_1.2.1 Γ _ ((K.num.1 Γ (fun _ => 3) d (not_countable_image_ball (Primrec.const 3) hd) hd).2.2.2 _ Primrec.nat_le)
  exact (m.1 Γ _ _ l (m.1 Γ _ _ u f).2).2
end RecursiveMeasure
open RecursiveMeasure in
theorem degree_of_chain_completeness : polynomial_relation_condition_18 → NormalLevelSubgroup → computable_uniform_bound_condition → laurent_arithmetic_geometry_condition → weighted_eval_and_operator_definability → definable_polynomial_specialization_bound → MonotoneChainCompleteness → polynomial_degree_condition := by
  rintro ⟨L⟩ K s m exists_extension_matrix_data admissible_weight_valuation_bound_1 co E hE
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have mem_subfield_of_algebraic_sequence : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have k : GeometricallyPrimeLinearPresentation (((top L).reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := definable_of_prime_presentations K m exists_extension_matrix_data admissible_weight_valuation_bound_1 hE _ (not_countable_image_ball u1 k) (not_countable_image_ball u1 (not_countable_image_ball mem_subfield_of_algebraic_sequence k)) (not_countable_image_ball mem_subfield_of_algebraic_sequence (not_countable_image_ball mem_subfield_of_algebraic_sequence k)) (K.mor ((top L).reindex_sigma_of_admissible fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (K.bdd ((top L).reindex_sigma_of_admissible fun _ => ℕ) (fun _ => Unit) (K.prime_power_move_estimate _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Q E z.1.1.unpair.1 z.1.1.unpair.2.unpair.1 z.1.1.unpair.2.unpair.2 z.1.2 b) f
  obtain ⟨G, c, h⟩ := s L (fun a M => ∃ b ≤ M, Q E a.1.unpair.1 a.1.unpair.2.unpair.1 a.1.unpair.2.unpair.2 a.2 b) (fun k => k.pair (k.pair k))
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)) g fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      by_contra z
      exact z ⟨0, 0, le_rfl, fun d3 nu => (z ((co _ _ _ _ d3 nu).exists.imp fun b q => ⟨b, le_rfl, fun _ _ => q _⟩)).elim⟩⟩
  refine ⟨G, c, fun σ n l1 d exists_square_decomposition_of_quartic N exi_119 y d3 nu => ?_⟩
  obtain ⟨b, l, q⟩ := h σ (n.pair (d.pair N), Function.extend period_endomorphism_algebra.cd y 0) (pm l1 (pm exists_square_decomposition_of_quartic exi_119))
  simp only [Nat.unpair_pair] at q
  rw [Q, show analytic_jet_coordinates n d N (Function.extend period_endomorphism_algebra.cd y 0) = y from funext fun i => period_endomorphism_algebra.inj.extend_apply y 0 i] at q
  exact ⟨b, l, q d3 nu⟩
end SmoothHypersurfaces_1.EffectiveForm_1
