import P.ExistsBallEventuallyRegular_M05599
set_option autoImplicit false

namespace ValuedFieldExtensions_3.EmbeddingParameters
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425
noncomputable section
variable {σ : RationalUltrascale}
section
variable {τ k L : Type} [Field k] {a b : τ → MvPolynomial τ k}
theorem regular_map_left_inverse [CommRing L] [Algebra k L] (h : ∀ j, bind₁ b (a j) = X j) (x : τ → L) : exists_ball_eventually_regular a (exists_ball_eventually_regular b x) = x :=
  funext fun j => (aeval_substitution_eq_aeval_bind b x (a j)).trans (by rw [h, aeval_X])
theorem bind_left_inverse (h : ∀ j, bind₁ b (a j) = X j) (G : MvPolynomial τ k) : bind₁ b (bind₁ a G) = G :=
  (aeval_substitution_eq_aeval_bind a b G).symm.trans (by rw [show exists_ball_eventually_regular a b = X from funext h, aeval_X_left_apply])
theorem homogeneous_bind_linear (h : ∀ j, (b j).IsHomogeneous 1) {G : MvPolynomial τ k} {e : ℕ} (g : G.IsHomogeneous e) :
    (bind₁ b G).IsHomogeneous e := by
  have := g.aeval b h
  rwa [one_mul] at this
theorem homogeneous_component_bind_linear (h : ∀ j, (b j).IsHomogeneous 1) (G : MvPolynomial τ k) (m : ℕ) :
    homogeneousComponent m (bind₁ b G) = bind₁ b (homogeneousComponent m G) := by
  conv_lhs => rw [← sum_homogeneousComponent G, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun n _ => homogeneousComponent_of_mem (homogeneous_bind_linear h (homogeneousComponent_isHomogeneous n G)), Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using e), map_zero]
theorem coordinate_map_smul [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) (c : L) (x : τ → L) : exists_ball_eventually_regular b (c • x) = c • exists_ball_eventually_regular b x := by
  rw [homogeneous_family_smul_pow h, pow_one]
theorem homogeneous_linear_eval_zero [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) : exists_ball_eventually_regular b (0 : τ → L) = 0 := by
  simpa using coordinate_map_smul h (0 : L) 0
theorem aeval_mem_span_of_homogeneous_one [CommRing L] [Algebra k L] {G : MvPolynomial τ k} (g : G.IsHomogeneous 1) (x : τ → L) :
    aeval x G ∈ Submodule.span k (Set.range x) :=
  (Submodule.span_le (p := (Submodule.span k (Set.range x)).comap (aeval x : _ →ₐ[k] L).toLinearMap)).2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨j, (aeval_X x j).symm⟩) (homogeneousSubmodule_one_eq_span_X.le g)
theorem specialization_mem_span [Fintype τ] [Field L] [Algebra k L] {O : ValuationSubring L} (o : Over k O) {x : τ → L} {u : L}
    (h : u ∈ Submodule.span k (Set.range x)) : O.valuation u ≤ sup_coordinate_valuation O x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact RationalUltrascale.valuation_le_sup_coordinate O x j
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
end

structure LinearSubstitutionData (D : ModularDivisibilityData σ) where
  (a b F : Fin (D.M + 1) → OrthogonalTripotentDecomposition D.M σ.Q)
  ha : ∀ j, (a j).IsHomogeneous 1
  hb : ∀ j, (b j).IsHomogeneous 1
  norm_bound_operator_action : ∀ j, bind₁ b (a j) = X j
  bounded_aeval_int : ∀ j, bind₁ a (b j) = X j
  bounded_relation_complexity_of_section_coordinate : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, ArithmeticProjectorData (x j)) → ∀ j, ArithmeticProjectorData (exists_ball_eventually_regular a x j)
  norm_leading_coeff_mul_le : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, ArithmeticProjectorData (x j)) → ∀ j, ArithmeticProjectorData (exists_ball_eventually_regular b x j)
  I : Ideal (OrthogonalTripotentDecomposition D.M σ.Q)
  hI : ∀ G, G ∈ I ↔ bind₁ b G ∈ D.I
  hF : ∀ j, (F j).IsHomogeneous D.δ
  c : σ.Q
  c0 : c ≠ 0
  rel : ∀ j, bind₁ b (F j) - C c * bind₁ D.F (b j) ∈ D.I

namespace LinearSubstitutionData
variable {D : ModularDivisibilityData σ} (h : LinearSubstitutionData D)
section
variable {L : Type} [CommRing L] [Algebra σ.Q L] {x : Fin (D.M + 1) → L}
theorem aeval_eq_zero_of_solution (hx : ∀ G ∈ h.I, aeval x G = 0) : ∀ G ∈ D.I, aeval (exists_ball_eventually_regular h.a x) G = 0 := fun G g =>
  (aeval_substitution_eq_aeval_bind _ _ G).trans (hx _ ((h.hI _).2 (by rwa [bind_left_inverse h.norm_bound_operator_action])))
theorem coordinate_map_preserves_zeros (hx : ∀ G ∈ D.I, aeval x G = 0) : ∀ G ∈ h.I, aeval (exists_ball_eventually_regular h.b x) G = 0 := fun G g =>
  (aeval_substitution_eq_aeval_bind _ _ G).trans (hx _ ((h.hI _).1 g))
theorem addition_formula_derivatives (hx : ∀ G ∈ D.I, aeval x G = 0) : exists_ball_eventually_regular h.F (exists_ball_eventually_regular h.b x) = algebraMap σ.Q L h.c • exists_ball_eventually_regular h.b (exists_ball_eventually_regular D.F x) := funext fun j => by
  have := hx _ (h.rel j)
  rw [map_sub, map_mul, aeval_C, ← aeval_substitution_eq_aeval_bind, ← aeval_substitution_eq_aeval_bind, sub_eq_zero] at this
  exact this
theorem commutator_of_weight_vector (hx : ∀ G ∈ h.I, aeval x G = 0) : exists_ball_eventually_regular h.a (exists_ball_eventually_regular h.F x) = algebraMap σ.Q L h.c • exists_ball_eventually_regular D.F (exists_ball_eventually_regular h.a x) := by
  have := h.addition_formula_derivatives (h.aeval_eq_zero_of_solution hx)
  rw [regular_map_left_inverse h.bounded_aeval_int] at this
  rw [this, coordinate_map_smul h.ha, regular_map_left_inverse h.norm_bound_operator_action]
end
theorem hom : Hom h.I := fun G g m => (h.hI _).2 (homogeneous_component_bind_linear h.hb G m ▸ D.hom _ ((h.hI _).1 g) m)
theorem exists_map_of_embedding_families : ∀ G ∈ h.I, bind₁ h.F G ∈ h.I := fun G g => by
  have e : ∀ G, aeval (Ideal.Quotient.mkₐ σ.Q D.I ∘ X) G = 0 ↔ G ∈ D.I := fun G => by
    rw [← aeval_unique]; exact Ideal.Quotient.eq_zero_iff_mem
  rw [h.hI, ← e, ← aeval_substitution_eq_aeval_bind, ← aeval_substitution_eq_aeval_bind, h.addition_formula_derivatives fun G => (e G).2]
  exact homogeneous_ideal_vanishes_smul h.hom (h.coordinate_map_preserves_zeros fun G g => (aeval_substitution_eq_aeval_bind _ _ G).trans ((e _).2 (D.maps G g))) _ G g
def pre : FermionicVacuumRelations σ where
  M := D.M
  δ := D.δ
  two := D.two
  f i j := optional_place_transition (h.F j) i
  homogeneous_entries i j := homogeneous_option_lift (h.hF j) i
  F := h.F
  lim _ := eventually_rep_coeff _
  I := h.I
  prime := by
    have := D.prime
    exact (Ideal.ext h.hI : h.I = D.I.comap (bind₁ h.b)) ▸ Ideal.IsPrime.comap _
  hom := h.hom
  maps := h.exists_map_of_embedding_families
  nd x hx z := by
    have e := h.commutator_of_weight_vector hx
    rw [show exists_ball_eventually_regular h.F x = 0 from z, homogeneous_linear_eval_zero h.ha] at e
    rw [← regular_map_left_inverse h.bounded_aeval_int x, D.nd _ (h.aeval_eq_zero_of_solution hx) ((smul_eq_zero.1 e.symm).resolve_left h.c0), homogeneous_linear_eval_zero h.hb]
theorem regular_point_mem_domain {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ h.pre.P) : exists_ball_eventually_regular h.a x ∈ D.P :=
  exists_proportional_evaluation D.toFermionicVacuumRelations h.pre h.a h.ha (fun _ v => ⟨h.c, h.c0, h.commutator_of_weight_vector v⟩) hx
    (fun z => hx.1 (by rw [← regular_map_left_inverse h.bounded_aeval_int x, show exists_ball_eventually_regular h.a x = 0 from z]; exact homogeneous_linear_eval_zero h.hb)) (h.aeval_eq_zero_of_solution hx.2.1) (h.bounded_relation_complexity_of_section_coordinate x hx.2.2.1)
theorem permuted_entry_mem_differential_terms {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) : exists_ball_eventually_regular h.b x ∈ h.pre.P :=
  exists_proportional_evaluation h.pre D.toFermionicVacuumRelations h.b h.hb (fun _ v => ⟨h.c⁻¹, inv_ne_zero h.c0, (eq_inv_smul_iff₀ h.c0).2 (h.addition_formula_derivatives v).symm⟩) hx
    (fun z => hx.1 (by rw [← regular_map_left_inverse h.norm_bound_operator_action x, show exists_ball_eventually_regular h.b x = 0 from z]; exact homogeneous_linear_eval_zero h.ha)) (h.coordinate_map_preserves_zeros hx.2.1) (h.norm_leading_coeff_mul_le x hx.2.2.1)
theorem pow_mul_mem_of_span_mul_le {x : Fin (D.M + 1) → σ.Q} (hx : exists_ball_eventually_regular h.a x ∈ D.P) : x ∈ h.pre.P := regular_map_left_inverse h.bounded_aeval_int x ▸ h.permuted_entry_mem_differential_terms hx
def exists_limit_polynomial_system : ModularDivisibilityData σ where
  toFermionicVacuumRelations := h.pre
  κ := D.κ
  pos := D.pos
  dim := by
    have s : Function.Surjective ((Ideal.Quotient.mkₐ σ.Q D.I).comp (bind₁ h.b)) :=
      (Ideal.Quotient.mkₐ_surjective σ.Q D.I).comp fun G => ⟨_, bind_left_inverse h.norm_bound_operator_action G⟩
    exact ((Ideal.quotientEquivAlgOfEq σ.Q (Ideal.ext fun G => (h.hI G).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective s)).trdeg_eq.trans D.dim
  trace_span_of_paired_scalars x hx := by
    obtain ⟨e, he⟩ := D.trace_span_of_paired_scalars _ (h.regular_point_mem_domain hx)
    refine ⟨e * h.c⁻¹, h.pow_mul_mem_of_span_mul_le ?_⟩
    have := (coordinate_map_smul h.ha (e * h.c⁻¹) (exists_ball_eventually_regular h.F x)).trans (congrArg _ (h.commutator_of_weight_vector hx.2.1))
    rw [smul_smul, show e * h.c⁻¹ * algebraMap σ.Q σ.Q h.c = e from inv_mul_cancel_right₀ h.c0 e] at this
    exact this ▸ he
  dense G e g n :=
    let ⟨x, hx, z⟩ := D.dense _ e (homogeneous_bind_linear h.hb g) fun m => n ((h.hI G).2 m)
    ⟨_, h.permuted_entry_mem_differential_terms hx, fun y => z ((aeval_substitution_eq_aeval_bind h.b x G).symm.trans y)⟩
theorem tendsto_of_completion_fixed (c : D.modular_divisibility_data_condition) : h.exists_limit_polynomial_system.modular_divisibility_data_condition := by
  refine ⟨fun G g l => ?_, fun L _ _ x e u hu wed_100 => ?_⟩
  · exact (bind_left_inverse h.bounded_aeval_int G).symm.trans (by rw [c.1 _ ((h.hI G).1 g) (homogeneous_bind_linear h.hb l), map_zero]; rfl)
  have s : ∀ j, x j ∈ Submodule.span σ.Q (Set.range (exists_ball_eventually_regular h.a x)) := fun j =>
    congrFun (regular_map_left_inverse h.bounded_aeval_int x) j ▸ aeval_mem_span_of_homogeneous_one (h.hb j) (exists_ball_eventually_regular h.a x)
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => aeval_mem_span_of_homogeneous_one (h.ha j) x) (c.2 L (exists_ball_eventually_regular h.a x) (le_antisymm (fun G g => ?_)
    (h.aeval_eq_zero_of_solution e.ge)) u (adjoin_le_iff.2 (Set.range_subset_iff.2 fun j => ?_) hu) fun O o =>
      (wed_100 O o).trans (Finset.sup_le fun j _ => specialization_mem_span o (s j)))
  · exact bind_left_inverse h.norm_bound_operator_action G ▸ (h.hI _).1 (e.le ((aeval_substitution_eq_aeval_bind h.a x G).symm.trans g))
  · exact (Submodule.span_le (p := Subalgebra.toSubmodule (adjoin σ.Q (Set.range (exists_ball_eventually_regular h.a x))).toSubalgebra)).2 (subset_adjoin _ _) (s j)
end LinearSubstitutionData

theorem polynomial_expression_bound_map_of_monomials (D : ModularDivisibilityData σ) (a b : Fin (D.M + 1) → OrthogonalTripotentDecomposition D.M σ.Q) (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (norm_bound_operator_action : ∀ j, bind₁ b (a j) = X j) (bounded_aeval_int : ∀ j, bind₁ a (b j) = X j)
    (bounded_relation_complexity_of_section_coordinate : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, ArithmeticProjectorData (x j)) → ∀ j, ArithmeticProjectorData (exists_ball_eventually_regular a x j))
    (norm_leading_coeff_mul_le : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, ArithmeticProjectorData (x j)) → ∀ j, ArithmeticProjectorData (exists_ball_eventually_regular b x j)) : ∃ h : LinearSubstitutionData D, h.a = a ∧ h.b = b :=
  ⟨⟨a, b, fun j => bind₁ a (bind₁ D.F (b j)), ha, hb, norm_bound_operator_action, bounded_aeval_int, bounded_relation_complexity_of_section_coordinate, norm_leading_coeff_mul_le, D.I.comap (bind₁ b), fun _ => Iff.rfl, fun j => homogeneous_bind_linear ha (by
    have := (hb j).aeval D.F (induced_element_map D.toFermionicVacuumRelations)
    rwa [mul_one] at this), 1, one_ne_zero, fun j => by rw [bind_left_inverse norm_bound_operator_action, map_one, one_mul, sub_self]; exact zero_mem _⟩, rfl, rfl⟩

end
end ValuedFieldExtensions_3.EmbeddingParameters
