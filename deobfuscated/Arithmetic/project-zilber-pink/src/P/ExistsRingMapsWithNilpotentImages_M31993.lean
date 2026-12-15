import P.WeightedIrreducibilityBounds_M56581
import P.LocalCongruenceOfIntertwining_M77392

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.C.EvenHeightInequalities
open Matrix MvPolynomial K K.P AckermannBounds_1
variable {c : Sc} {τ τ' ι U U' : Type} [Fintype τ] [Fintype τ'] [CommRing U] [CommRing U'] {υ : τ → U} {a b : U} {i j k R : ℕ}

attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic
omit [Fintype τ] in
theorem extended_imaginary_part_bound {f : MvPolynomial τ ℤ} (p : ZeroFreePolydisc R f) (l : 2 ≤ R) (t : τ) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[4] R) (pderiv t f) := by
  classical
  refine ⟨le_trans (Finset.sup_le fun m h => le_trans ?_ (le_totalDegree (s := m + Finsupp.single t 1)
    (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv f m ▸ mem_support_iff.1 h))))) (p.1.trans (le_iterate_bounded_step 4 _)), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  rw [coeff_pderiv]
  by_cases o : m + Finsupp.single t 1 ∈ f.support
  · have := (monomial_le_degreeOf t o).trans ((degreeOf_le_totalDegree f t).trans p.1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact dependent_mul (p.2 _) (exists_int_eq_coordinate (K := ℤ) (c := m t + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega)) l
  · rw [notMem_support_iff.1 o, zero_mul]; exact zero_is_dependent ((by omega : 1 ≤ R).trans (le_iterate_bounded_step 4 _))
class Ari_100 (c : Sc) (υ : τ → U) (a : U) (j : outParam ℕ) : Prop where
  n : Fintype.card τ ≤ c.arithmetic_function_family_of_intertwining j
  h : ∃ f : MvPolynomial τ ℤ, ZeroFreePolydisc (c.arithmetic_function_family_of_intertwining j) f ∧ a = aeval υ f
namespace Ari_100
theorem up (h : Ari_100 c υ a i) (l : i ≤ j := by omega) : Ari_100 c υ a j := ⟨h.n.trans (c.up l), h.h.imp fun _ q => ⟨closed_projective_embedding_mono q.1 (c.up l), q.2⟩⟩
theorem reindex_bounded_family (k : ℕ) [h : Ari_100 c υ a j] (l : j ≤ k := by decide) : Ari_100 c υ a k := h.up l
theorem exists_complex_lattice_realization [h : ScaleDominates c (Fintype.card τ) k] (t : τ) : Ari_100 c υ (υ t) k := ⟨h.le, X t, zero_free_polydisc_variable (exists_rescaled_parameter_bounds (c.definable_vector_combination k)) t, (aeval_X _ _).symm⟩
section
variable [ScaleDominates c (Fintype.card τ) k]
instance int {z : ℤ} [h : ScaleDominates c z.natAbs i] : Ari_100 c υ (z : U) (max k i) := ⟨o097893 c _ _, C z, zero_free_polydisc_const (exists_int_eq_coordinate (K := ℤ)
  ((Int.natCast_natAbs z).ge.trans (Int.ofNat_le.2 (o097893 c _ _))) (exists_rescaled_parameter_bounds (c.definable_vector_combination _))), by simp⟩
instance linear_differential_operator_identity {n : ℕ} [h : ScaleDominates c n i] : Ari_100 c υ (n : U) (max k i) := Int.cast_natCast (R := U) n ▸ int (z := n) (h := h)
instance exists_bounded_local_ideal_expansion : Ari_100 c υ (0 : U) (max k 0) := Nat.cast_zero (R := U) ▸ linear_differential_operator_identity (h := ⟨Nat.zero_le _⟩)
instance tendsto_of_flat_valuation_transfer : Ari_100 c υ (1 : U) (max k 0) := Nat.cast_one (R := U) ▸ linear_differential_operator_identity (h := ⟨exists_rescaled_parameter_bounds c.exi_138⟩)
instance exists_ring_maps_with_nilpotent_images : Ari_100 c υ (2 : U) (max k 0) := linear_differential_operator_identity (n := 2) (h := ⟨exists_rescaled_parameter_bounds c.exi_138⟩)
variable {t : Finset ι} {f : ι → U} [ScaleDominates c t.card i]
theorem pol_100 (h : ∀ x ∈ t, Ari_100 c υ (f x) j) : Ari_100 c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨o097893 c _ _, ∑ x ∈ t, g x, closed_projective_embedding_mono (monomial_sum_bound (o097893 c _ _) p) (c.optional_place_transition _ 4), by rw [map_sum]; exact Finset.sum_congr rfl e⟩
theorem witt_filtration_finset_prod (h : ∀ x ∈ t, Ari_100 c υ (f x) j) : Ari_100 c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨o097893 c _ _, ∏ x ∈ t, g x, closed_projective_embedding_mono (polynomial_bounds_prod (o097893 c _ _) (o097893 c _ _) p) (c.optional_place_transition _ 8), by rw [map_prod]; exact Finset.prod_congr rfl e⟩
instance [h : ∀ x, Ari_100 c υ (f x) j] : Ari_100 c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := pol_100 fun x _ => h x
instance [h : ∀ x, Ari_100 c υ (f x) j] : Ari_100 c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := witt_filtration_finset_prod fun x _ => h x
end
section
variable [h : Ari_100 c υ a i] [h' : Ari_100 c υ b j]
instance computable_ite {p : Prop} {_ : Decidable p} : Ari_100 c υ (if p then a else b) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance add : Ari_100 c υ (a + b) (max i j + 1) := by
  have : ScaleDominates c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : Ari_100 c υ (∑ x : Bool, if x then a else b) _).up
instance mul : Ari_100 c υ (a * b) (max i j + 1) := by
  have : ScaleDominates c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : Ari_100 c υ (∏ x : Bool, if x then a else b) _).up
omit h' in
instance exi_106 : Ari_100 c υ (-a) (i + 1) := by
  have : ScaleDominates c (Fintype.card τ) i := ⟨h.n⟩
  have : ScaleDominates c (-1 : ℤ).natAbs 0 := ⟨exists_rescaled_parameter_bounds c.exi_138 (k := 1)⟩
  simpa using (inferInstance : Ari_100 c υ ((-1 : ℤ) * a) _).up
omit h' in
instance pow {n : ℕ} [ScaleDominates c n j] : Ari_100 c υ (a ^ n) (max i j + 1) := by
  have : ScaleDominates c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : Ari_100 c υ (∏ _ ∈ Finset.range n, a) _).up
instance fg_adjoin_and_is_transcendence_basis : Ari_100 c υ (a - b) (max i (j + 1) + 1) := (sub_eq_add_neg a b).symm ▸ inferInstance
end
section
variable [ScaleDominates c (Fintype.card τ) k] {n : ℕ} [ScaleDominates c n i] {M : Matrix (Fin n) (Fin n) U} [h : ∀ p q, Ari_100 c υ (M p q) j]
instance det : Ari_100 c υ M.det (max k (max i j) + 3) := by
  have : ScaleDominates c (Fintype.card (Equiv.Perm (Fin n))) (i + 1) := ScaleDominates.symplectic_similitude_restriction Fintype.card_perm
  have (e : ℤˣ) : ScaleDominates c (e : ℤ).natAbs 0 := ⟨(Int.units_natAbs e).trans_le (exists_rescaled_parameter_bounds c.exi_138)⟩
  rw [det_apply']
  exact up inferInstance
instance exists_spanning_families_of_power_bound {p q} : Ari_100 c υ (M.adjugate p q) (max k (max i j) + 3) := by
  have (u v : Fin n) : Ari_100 c υ (M.updateRow q (Pi.single p 1) u v) (max k j) := by
    rw [updateRow_apply, Pi.single_apply]; exact up inferInstance
  rw [adjugate_apply]
  exact up inferInstance
end
variable {x : τ' → U'} {a' : U'} (ψ : U' →+* U) [n : ScaleDominates c (Fintype.card τ) j] (h : Ari_100 c x a' j) (h' : ∀ t, Ari_100 c υ (ψ (x t)) j)
include h h'
theorem ev : Ari_100 c υ (ψ a') (j + 1) := by
  obtain ⟨f, p, rfl⟩ := h.h
  choose g q e using fun t => (h' t).h
  refine ⟨o097893 c _ _, bind₁ g f, closed_projective_embedding_mono (zero_free_polydisc_bind_1 n.le h.n (exists_rescaled_parameter_bounds (c.definable_vector_combination j)) q p) (c.optional_place_transition _ 28), ?_⟩
  rw [aeval_bind₁, ← funext e]
  exact comp_aeval_apply x ψ.toIntAlgHom f
theorem aev_100 (d : Derivation ℤ U U) (hd : ∀ t, Ari_100 c υ (d (ψ (x t))) j) : Ari_100 c υ (d (ψ a')) (j + 4) := by
  classical
  obtain ⟨f, p, rfl⟩ := h.h
  have e (f : MvPolynomial τ' ℤ) : d (ψ (aeval x f)) = ∑ t, ψ (aeval x (pderiv t f)) * d (ψ (x t)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
    | mul_X p i u =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, u, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc, pderiv_X, Pi.single_apply]
      simp [apply_ite]
  have (t : τ') : Ari_100 c υ (ψ (aeval x (pderiv t f))) (j + 1 + 1) := ev ψ (n := ⟨o097893 c _ _⟩) ⟨h.n.trans c.up, _,
    closed_projective_embedding_mono (extended_imaginary_part_bound p (exists_rescaled_parameter_bounds (c.definable_vector_combination j)) t) (c.optional_place_transition _ 4), rfl⟩ fun t => (h' t).up
  have : ScaleDominates c (Fintype.card τ') j := ⟨h.n⟩
  rw [e]
  exact up inferInstance
omit n h h'
theorem hom_100 [n : ScaleDominates c (Fintype.card τ) j] [ScaleDominates c R 0] {f : MvPolynomial τ ℤ} (h : PolynomialExpressionBound R f) : Ari_100 c υ (aeval υ f) j :=
  ⟨n.le, f, ⟨h.1.trans (o097893 c _ _), fun m => exists_int_eq_coordinate (K := ℤ) ((h.2 m).trans (Int.ofNat_le.2 (o097893 c _ _))) (exists_rescaled_parameter_bounds (c.definable_vector_combination _))⟩, rfl⟩
theorem bounded_aeval_of_common_denominator (h : Ari_100 c υ a j) : HasComplexityBound (c.arithmetic_function_family_of_intertwining (j + 1)) υ a := h.h.imp fun f q => ⟨⟨q.1.1.trans c.up, fun m => by
  have := (box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (dependent_map (Int.castRingHom ℂ) (q.1.2 m))).1
  rw [eq_intCast, Complex.norm_intCast] at this
  exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (o097893 c (c.arithmetic_function_family_of_intertwining j + 1) _))⟩, q.2⟩
theorem toC (h : Ari_100 c υ a j) : ∃ f : MvPolynomial τ ℂ, ZeroFreePolydisc (c.arithmetic_function_family_of_intertwining j) f ∧ ∀ ψ : U →+* ℂ, ψ a = eval (ψ ∘ υ) f := by
  obtain ⟨f, p, rfl⟩ := h.h
  exact ⟨f.map (Int.castRingHom ℂ), ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m => by
    rw [coeff_map]; exact dependent_map _ (p.2 m)⟩, fun ψ => (comp_aeval_apply υ ψ.toIntAlgHom f).trans (eval₂_eq_eval_map _ _ _)⟩
end Ari_100

theorem eq_zero_of_grid_vanishing (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) {α : Type} [WeightedAutomorphyFactor ℂ α] (g : ContainsSpecialLinear_1 R) (n : smooth_transition_chain_rule ℂ α ≤ R) (n' : Fintype.card τ ≤ R) {S : α × (τ → ℂ) → Prop} (h : bounded_automorphy_condition R S)
    {a : α} {b : MvPolynomial τ ℂ} (exi_122 : b ≠ 0) (hb : ∀ x, eval x b ≠ 0 → S (a, x)) :
    ∃ x : τ → ℕ, (∀ t, x t ≤ A 4 R) ∧ S (a, Nat.cast ∘ x) := by
  classical
  by_contra! o
  have e := ((eval_eq_zero_of_mapped_theta_vanishing α τ R (¬S ·) a g n n' fun _ _ _ _ e k u => k (h _ _ _ _ (is_symm_smul_single_zero e) u)).2 _ (Set.mem_insert _ _)).1
  refine exi_122 ((Ideal.span_le (I := ⊥)).2 (fun f q => eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => (Finset.range (A 4 R + 1)).image Nat.cast) (fun t => ?_) fun x u => ?_) (e.le fun x u => by_contra fun v => u (hb x v)))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree f t).trans q.2)
  · choose y v w using fun t => Finset.mem_image.1 (u t)
    obtain rfl : Nat.cast ∘ y = x := funext w
    exact q.1 _ (o y fun t => Finset.mem_range_succ_iff.1 (v t))
theorem residue_maps_localization (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (g : ContainsSpecialLinear_1 R) (h : compatible_residue_maps R υ) {e : U} (he : IsIdempotentElem e) :
    compatible_residue_maps (A 20 R) (algebraMap U (Localization.Away e) ∘ υ) := by
  classical
  obtain ⟨n, top, bounded_polynomial_projection⟩ := h
  have l := le_expanded_bound_of_level_le 10 R
  refine ⟨n.trans (le_expanded_bound_of_level_le _ _), by
    rw [Set.range_comp, ← RingHom.map_closure, top, ← RingHom.range_eq_map, RingHom.range_eq_top]
    exact IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he, ?_⟩
  obtain ⟨H, rfl⟩ : ∃ H : MvPolynomial τ ℤ, aeval υ H = e := (Subring.closure_le (t := (aeval (R := ℤ) υ).toRingHom.range)).2
    (Set.range_subset_iff.2 fun t => ⟨X t, aeval_X _ _⟩) (top.ge trivial)
  have v (x : U →+* ℂ) : aeval (x ∘ υ) (H.map (algebraMap ℤ ℂ)) = x (aeval υ H) :=
    (aeval_map_algebraMap ℂ _ _).trans (comp_aeval_apply υ x.toIntAlgHom H).symm
  generalize H.map (algebraMap ℤ ℂ) = G, aeval υ H = e at v he ⊢
  obtain ⟨Z, int_109⟩ : ∃ Z : (τ → ℂ) → Prop, Z = fun ξ => ∃ x : U →+* ℂ, ξ = x ∘ υ := ⟨_, rfl⟩
  have mem_matrix_algebra_of_adjoint : bounded_automorphy_condition (A 10 R) fun p : Unit × (τ → ℂ) => Z p.2 := by
    have : ScaleDominates (coordinate_row_pairing g) (Fintype.card τ) 0 := ⟨n⟩
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing g) (int_109 ▸ bounded_polynomial_projection : bounded_automorphy_condition R Z)).comp
    exact quotient_mem_of_not_exceptional (coordinate_row_pairing g) 10
  subst int_109
  rintro _ _ _ ξ E ⟨y, rfl⟩
  let x := y.comp (algebraMap U _)
  have x1 : x e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit ((IsLocalization.Away.algebraMap_isUnit e).map y)).1 (he.map x)
  obtain ⟨x', rfl⟩ := expression_bound_condition_mono bounded_polynomial_projection (le_expanded_bound_of_level_le 20 R) _ _ _ _ E ⟨x, rfl⟩
  have := RingHom.ker_isPrime (aeval (R := ℂ) (x ∘ υ))
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ {ξ | ∃ x : U →+* ℂ, ξ = x ∘ υ})
    (J := RingHom.ker (aeval (R := ℂ) (x ∘ υ))) fun f u => u _ ⟨x, rfl⟩
  have z := expression_bound_condition_mono (zero_locus_bound ((g.trans l).trans (le_expanded_bound_of_level_le 9 _)) ((n.trans l).trans (le_expanded_bound_of_level_le 9 _)) (((eval_eq_zero_of_mapped_theta_vanishing Unit τ _ _ () (g.trans l) (Nat.zero_le _)
    (n.trans l) mem_matrix_algebra_of_adjoint).2 q (.inr bracket_quadratic_form_le)).2 (·.elim))) (le_refl (A 20 R)) _ _ _ _ E definable_formula_exists_arrays
  have deformed_anticommutator : x' e = 1 := by
    refine ((bracket_quadratic_form_le.1.1.mem_or_mem (bracket_quadratic_form_le.1.2 (show G * (G - 1) ∈ _ from ?_))).elim (fun u => absurd ((v x).symm.trans (definable_formula_exists_arrays u)) (by simp [x1]))
      fun u => by simpa only [map_sub, map_one, v, sub_eq_zero] using z _ u)
    rintro _ ⟨w, rfl⟩
    rw [map_mul, map_sub, map_one, v, mul_sub, mul_one, ← map_mul, he, sub_self]
  exact ⟨IsLocalization.Away.lift e (deformed_anticommutator ▸ isUnit_one), funext fun t => (IsLocalization.Away.lift_eq _ _ _).symm⟩

end PolynomialMethods.C.EvenHeightInequalities
