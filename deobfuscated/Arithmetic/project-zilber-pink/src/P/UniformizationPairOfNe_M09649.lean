module

public import P.ExistsHomogeneousOfBoundedPolynomial_M92896

import P.SumCharacterMap_M52599
import P.FinsetSumCharacterCongr_M90102

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (exists_pairing_cone_subset_polar prime_condition_of_surjective uniformized_polar_family_bound modular_row_induction)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (finite_family_measure_condition)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.finite_family_measure_condition
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.finite_family_measure_condition (sum_character_erase_pair)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.finite_family_measure_condition
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter

open scoped NNReal BigOperators Matrix

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : fib_100 p j} {d : ℕ}
    {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem sum_assignment_terms {q : ℕ} (a : ℕ →₀ ZMod q) (ω : characteristic_locus) :
    gram_form_eq_quadratic_of_sum q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => exists_geometric_bound_of_generators q (ι l) ω) a := rfl

theorem linear_independent_finitary_images {R : Type} [CommRing R] (g : finitary_linear_group R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have hb : LinearIndependent R fun l : ℕ => (Finsupp.single l 1 : ℕ →₀ R) := by
    simpa using (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)).linearIndependent
  exact (hb.comp Subtype.val Subtype.val_injective).map' (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)).toLinearMap
    (LinearEquiv.ker _)

theorem projective_matrix_descent {R : Type} [CommRing R] [Nontrivial R] {g g' : finitary_linear_group R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s')
          (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  let G : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g
  let G' : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g'
  let v : s → ℕ →₀ R := fun β => G (Finsupp.single β 1)
  let v' : s' → ℕ →₀ R := fun α => G' (Finsupp.single α 1)
  have wed_100 : LinearIndependent R v := linear_independent_finitary_images g s
  have hv' : LinearIndependent R v' := linear_independent_finitary_images g' s'
  have hr : Set.range v = (fun l : ℕ => G (Finsupp.single l 1)) '' ↑s := by ext y; simp [v]
  have hr' : Set.range v' = (fun l : ℕ => G' (Finsupp.single l 1)) '' ↑s' := by ext y; simp [v']
  have heq : Submodule.span R (Set.range v') = Submodule.span R (Set.range v) := by
    rw [hr, hr', e]
  let b := Module.Basis.span wed_100
  let b'' := (Module.Basis.span hv').map (LinearEquiv.ofEq _ _ heq)
  let i : s ≃ s' := b.indexEquiv b''
  let b' := b''.reindex i.symm
  have hb' : ∀ α, ((b' α : _) : ℕ →₀ R) = v' (i α) := by
    intro α; simp [b', b'', Module.Basis.span_apply]
  refine ⟨i, (b.toMatrix b').transpose, ?_, fun α => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    have := b.invertibleToMatrix b'
    exact isUnit_of_invertible _
  · have key := congrArg Subtype.val (b.sum_repr (b' α))
    rw [hb'] at key
    change v' (i α) = _; rw [← key]
    simp [Module.Basis.toMatrix_apply, Matrix.transpose_apply, b, Module.Basis.span_apply, v]
    rfl

theorem generated_orbit_image_bound (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq (1 : fib_100 p j) '' Finset.range d) := by
  have himage : ∀ g' : fib_100 p j, exists_fraction_of_adjoin_eq g' '' ↑(Finset.range d) =
      (g' : weighted_polynomial_submodule_of_lattice_pairs p j ≃ₗ[ZMod (p ^ (j + 1))] weighted_polynomial_submodule_of_lattice_pairs p j).toLinearMap ''
        ((fun l => (Finsupp.single l 1 : weighted_polynomial_submodule_of_lattice_pairs p j)) '' ↑(Finset.range d)) := by
    intro g'; rw [Set.image_image]; rfl
  rw [himage, himage, Submodule.span_image, Submodule.span_image, ←
      Finsupp.supported_eq_span_single]
  set S := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (↑(Finset.range d) : Set ℕ)
  set G := (g : weighted_polynomial_submodule_of_lattice_pairs p j ≃ₗ[ZMod (p ^ (j + 1))] weighted_polynomial_submodule_of_lattice_pairs p j).toLinearMap
  have le : S.map G ≤ S := by
    refine Submodule.map_le_iff_le_comap.2
        ((Finsupp.supported_eq_span_single (α := ℕ) (ZMod (p ^ (j + 1)))
        (↑(Finset.range d) : Set ℕ)).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, rfl⟩
    exact (Finsupp.mem_supported (ZMod (p ^ (j + 1))) _).2 (hg.2 l (Finset.mem_range.1 hl))
  have : Finite S := Finite.of_injective (fun v : S => fun i : Finset.range d => (v : weighted_polynomial_submodule_of_lattice_pairs p j) i)
      fun v w e => by
    ext i
    by_cases hi : i ∈ Finset.range d
    · exact congrFun e ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hi (v.2 h), Finsupp.notMem_support_iff.1 fun
        h => hi (w.2 h)]
  let f : S →ₗ[ZMod (p ^ (j + 1))] S := G.restrict fun v wed_100 => le ⟨v, wed_100, rfl⟩
  have hf : Function.Surjective f := Finite.injective_iff_surjective.1 fun v w e =>
    Subtype.ext ((g : weighted_polynomial_submodule_of_lattice_pairs p j ≃ₗ[ZMod (p ^ (j + 1))] weighted_polynomial_submodule_of_lattice_pairs p j).injective (congrArg Subtype.val e))
  have one : S.map ((1 : fib_100 p j) : weighted_polynomial_submodule_of_lattice_pairs p j ≃ₗ[ZMod (p ^ (j + 1))] weighted_polynomial_submodule_of_lattice_pairs p j).toLinearMap = S := by
    convert Submodule.map_id S using 2
    exact LinearMap.ext fun _ => rfl
  rw [one]
  refine le_antisymm le fun v wed_100 => ?_
  obtain ⟨w, hw⟩ := hf ⟨v, wed_100⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit [Fact p.Prime] in
theorem quadratic_orbit_observable {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s)) :
    observable_relation (gram_form_eq_quadratic_of_sum _ ι a) fun ω (l : s) => exists_homogeneous_of_bounded_polynomial ι g l ω := by
  intro ω ω' e
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨l, hl, rfl⟩ := h
    exact congrFun e ⟨l, hl⟩
  | zero => simp [sum_assignment_terms]
  | add a b _ _ ha hb => simp only [sum_assignment_terms, map_add] at ha hb ⊢; rw [ha, hb]
  | smul c a _ ha => simp only [sum_assignment_terms, map_smul] at ha ⊢; rw [ha]

theorem siegel_uniformization_linear_combination {R : Type} [CommRing R] [Fintype R] {E : σ → characteristic_locus → R} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (M α) E ω := by
  have := hM.invertible
  have h_loc_24996 : (fun ω α => polynomial_expression_bound_map_of_monomials (M α) E ω) = fun ω => (Matrix.toLinearEquiv' M this).toEquiv fun
      β => E β ω := by
    funext ω α
    change _ = (M *ᵥ fun β => E β ω) α
    simp [polynomial_expression_bound_map_of_monomials, Matrix.mulVec, dotProduct]
  rw [h_loc_24996]
  exact Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hE _

theorem uniformization_pair_of_ne {R : Type} [AddCommGroup R] [Fintype R] {E : σ → characteristic_locus → R}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : siegel_uniformization_1 (exi_114 (E a) (E b)) :=
  hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ => R) a).prod
      (Pi.evalAddMonoidHom (fun _ => R) b))
    fun v => ⟨Function.update (fun _ => v.2) a v.1, by simp [hab.symm]⟩)

structure ControlledMovingFrame (x : ReductionCompatible W (j + 1)) (m : ℝ) : Prop where
  equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment x
  flat : Le x x
  indicator_transform_le_smul : Le x (witt_lift_matrix_condition W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, siegel_uniformization_1 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (witt_lift_matrix_condition W E) (x E) = m

def V (ι : ℕ ↪ ℕ) (x : ReductionCompatible W (j + 1)) (g : fib_100 p j)
    (s : Finset ℕ) : W.M.F := prime_power_fiber_scaling_finset_sum s fun l => x (exists_homogeneous_of_bounded_polynomial ι g l)

variable {x y : ReductionCompatible W (j + 1)} {m : ℝ}

theorem smul_orbit_eq_mul (hx : Eqv x) (g' : fib_100 p j) : lie_representation_of_adjoint_generation _ ι g' • V ι x g s = V ι x (g' * g) s := by
  unfold ResidueLinearAlgebra.V
  rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character_1]
  refine finset_sum_character_congr_1 fun l _ => ?_
  rw [hx _ _ (Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.uniformization_of_reindexed_orbit ι g l), Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.orbit_matrix_mul]

theorem depends_on_prime_indices (hx : Eqv x) (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : supported_on_variables (prime_measure_indices (p ^ (j + 1)) ι d)
    (V ι x g (Finset.range d)) := by
  intro σ I hσ hdisj
  unfold ResidueLinearAlgebra.V
  rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character_1]
  refine finset_sum_character_congr_1 fun l hl => ?_
  rw [hx _ _ (Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.uniformization_of_reindexed_orbit ι g l)]
  congr 1
  exact Ari_102.PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on hσ hdisj.symm
    (Ari_102.PrimeLocalAnalysis.depends_on_of_support_subset_range ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]

theorem lift_condition_of_prime_power_window {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G) :
    ControlledMovingFrame (G.up (j + 1)) (j * det_scaled_evaluations_eq_smul η) :=
  let ⟨equivariant_filtration_assignment_of_approx, flat, le_growth_function, unit, mass, _⟩ := Ari_102.PrimeLocalAnalysis.Num_100.lifted_filtration_properties h hG (Nat.le_succ j)
  ⟨equivariant_filtration_assignment_of_approx, flat, le_growth_function, unit, mass⟩

theorem exists_finite_measure_representation (hx : EquivariantFiltrationAssignment x) {E : σ → characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, mem_polar_cone_1 y :=
  exists_pairing_cone_subset_polar (joint_iff_marginals_and_independence.1 hE).2 (x := fun α => x (E α)) fun α =>
    ⟨hx.preserved_under_nonneg_shift _ ((joint_iff_marginals_and_independence.1 hE).1 α), Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv ((joint_iff_marginals_and_independence.1 hE).1 α)⟩

private theorem uniform_update_of_recoverable {Γ : Type} [Fintype Γ] {E : σ → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    siegel_uniformization_1 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (uniform_fibers_of_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)))
      using 3 with ω α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem gram_form_linear_fraction_expansion {q : ℕ} (ι : ℕ ↪ ℕ) {τ : Type} [Fintype τ] (c : τ → ZMod q)
    (a : τ → ℕ →₀ ZMod q) :
    gram_form_eq_quadratic_of_sum q ι (∑ β, c β • a β) = polynomial_expression_bound_map_of_monomials c fun β => gram_form_eq_quadratic_of_sum q ι (a β) := by
  funext ω
  simp only [sum_assignment_terms, map_sum, map_smul, polynomial_expression_bound_map_of_monomials, smul_eq_mul]

private theorem linear_generators_update {R : Type} [CommRing R] (M : Matrix σ σ R) (E : σ → characteristic_locus → R)
    (a : σ) (r : σ → R) :
    (fun α => polynomial_expression_bound_map_of_monomials (M.updateRow a r α) E) = Function.update (fun α => polynomial_expression_bound_map_of_monomials (M α) E) a (polynomial_expression_bound_map_of_monomials r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem is_local_ring_zmod_prime_power (p j : ℕ) [hp : Fact p.Prime] : IsLocalRing
    (ZMod (p ^ (j + 1))) := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) hp.out.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : IsUnit a
  · exact Or.inl ha
  refine Or.inr (IsNilpotent.isUnit_one_sub ⟨j + 1, ?_⟩)
  have com_102 : ¬ (a.val).Coprime (p ^ (j + 1)) := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ : p ∣ a.val := by
    by_contra hdvd
    exact com_102 (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd).symm)
  rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]

private theorem metric_box_unit_action {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}
    {j : ℕ} {x : ReductionCompatible W (j + 1)} {m : ℝ} (hx : ResidueLinearAlgebra.ControlledMovingFrame x m) {A B : characteristic_locus → ZMod (p ^ (j + 1))}
    (hAB : siegel_uniformization_1 (exi_114 A B)) (u : (ZMod (p ^ (j + 1)))ˣ) :
    MetricCone.box (x fun ω => A ω + u * B ω) (x B) = MetricCone.box (x A) (x B) := by
  have hB : siegel_uniformization_1 B := (Ari_102.PrimeLocalAnalysis.uniform_pair_iff.1 hAB).2.1
  have h_loc_17734 : siegel_uniformization_1 (exi_114 A fun ω => (u : ZMod (p ^ (j + 1))) * B ω) :=
    hAB.comp (uniform_fibers_of_equiv ((Equiv.refl _).prodCongr (Units.mulLeft u)))
  have key := hx.flat A (fun ω => (u : ZMod (p ^ (j + 1))) * B ω) h_loc_17734
  rwa [hx.unit u B hB] at key

private theorem metric_box_residue_translation {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}
    {j : ℕ} {x : ReductionCompatible W (j + 1)} {m : ℝ} (hx : ResidueLinearAlgebra.ControlledMovingFrame x m) {A B : characteristic_locus → ZMod (p ^ (j + 1))}
    (hAB : siegel_uniformization_1 (exi_114 A B)) (c : ZMod (p ^ (j + 1))) :
    MetricCone.box (x fun ω => A ω + c * B ω) (x B) = MetricCone.box (x A) (x B) := by
  have := is_local_ring_zmod_prime_power p j
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with ⟨u, rfl⟩ | ⟨u, hu⟩
  · exact metric_box_unit_action hx hAB u
  · have hAB' : siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω) B) := Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.siegel_uniformization_unit_shear hAB
    have hc : (fun ω => A ω + c * B ω) = fun ω => (A ω + B ω) + ↑(-u) * B ω := by
      funext ω
      rw [Units.val_neg, hu]
      ring
    have bounded_field_representation_one : (fun ω => A ω + B ω) = fun ω => A ω + ↑(1 : (ZMod (p ^ (j + 1)))ˣ) * B ω := by
      funext ω
      simp
    rw [hc, metric_box_unit_action hx hAB' (-u), bounded_field_representation_one, metric_box_unit_action hx hAB 1]

theorem sum_character_generators_eq (hx : ControlledMovingFrame x m) {E : σ → characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (polynomial_expression_bound_map_of_monomials (M α) E)) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (E α) := by
  have h_loc_15824 : ∀ F : σ → characteristic_locus → ZMod (p ^ (j + 1)), (siegel_uniformization_1 fun ω α => F α ω) → ∀ a b : σ, a ≠ b →
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (F α)) =
        (x (F a) ⊞₂ x (F b)) ⊞₂ prime_power_fiber_scaling_finset_sum ((Finset.univ.erase a).erase b) fun α => x (F α) :=
    fun F hF a b hab => let ⟨K, hK, hmem, _⟩ := exists_finite_measure_representation hx.equivariant_filtration_assignment_of_approx hF
      PrimeMeasureTheory_1.finite_family_measure_condition.sum_character_erase_pair ⟨K, hK, fun i _ => hmem i⟩ (Finset.mem_univ a)
          (Finset.mem_univ b) hab
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun N =>
    (siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (N α) E ω) ∧
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (polynomial_expression_bound_map_of_monomials (N α) E)) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (E α)
  have mat_109 : (∀ N (l : σ) (β : (ZMod (p ^ (j + 1)))ˣ), P N → P
      (N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l))) ∧
      ∀ N (l l' : σ) (c : ZMod (p ^ (j + 1))), l ≠ l' → P N → P
          (N.updateRow l (N l + c • N l')) := by
    refine ⟨fun N l β hN => ?_, fun N l l' c hll hN => ?_⟩
    · have height_bihomogeneous_le : ∀ α, polynomial_expression_bound_map_of_monomials ((N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l)) α) E =
          Function.update (fun α => polynomial_expression_bound_map_of_monomials (N α) E) l (fun ω => β * polynomial_expression_bound_map_of_monomials (N l) E ω) α := by
        intro α; rw [congrFun (linear_generators_update N E l _) α]; congr 1
        funext ω; simp [polynomial_expression_bound_map_of_monomials, Finset.mul_sum, mul_assoc]
      simp only [P, height_bihomogeneous_le]
      refine ⟨uniform_update_of_recoverable hN.1 l (fun v => β * v l)
        fun v w hvw he => by simpa using he, ?_⟩
      refine Eq.trans (finset_sum_character_congr_1 fun α _ => ?_) hN.2
      rcases eq_or_ne α l with rfl | hα
      · simp only [Function.update_self]; exact hx.unit β _ ((joint_iff_marginals_and_independence.1 hN.1).1 α)
      · simp only [Function.update_of_ne hα]
    · set F := fun α => polynomial_expression_bound_map_of_monomials (N α) E
      have height_bihomogeneous_le : ∀ α, polynomial_expression_bound_map_of_monomials ((N.updateRow l (N l + c • N l')) α) E =
          Function.update F l (fun ω => F l ω + c * F l' ω) α := by
        intro α; rw [congrFun (linear_generators_update N E l _) α]; congr 1
        funext ω; simp [F, polynomial_expression_bound_map_of_monomials, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hU : siegel_uniformization_1 fun ω α => Function.update F l (fun ω => F l ω + c * F l' ω) α ω :=
        uniform_update_of_recoverable hN.1 l (fun v => v l + c * v l')
          fun v w hvw he => by
            rw [hvw l' hll.symm] at he
            exact add_right_cancel he
      simp only [P, height_bihomogeneous_le]
      refine ⟨hU, Eq.trans ?_ hN.2⟩
      rw [h_loc_15824 _ hU l l' hll,
        h_loc_15824 _ hN.1 l l' hll,
        Function.update_self, Function.update_of_ne hll.symm,
        metric_box_residue_translation hx (uniformization_pair_of_ne hN.1 hll) c]
      congr 1
      refine finset_sum_character_congr_1 fun α hα => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]
  have bounded_field_representation_one : ∀ α, polynomial_expression_bound_map_of_monomials ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α =>
    funext fun ω => by simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
  have hP1 : P 1 := ⟨by simpa only [bounded_field_representation_one] using hE, by simp only [bounded_field_representation_one]⟩
  exact (modular_row_induction (n := j) ∅ P hP1 mat_109.1
      (fun N l l' h _ hN => by simpa using mat_109.2 N l l' 1 h hN)
    (fun N l l' h hN => mat_109.2 N l l' _ h hN) M hM (by simp)).2

theorem exists_polar_cone_witness (hx : EquivariantFiltrationAssignment x) (ι : ℕ ↪ ℕ) (g : fib_100 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ l ∈ s, x (exists_homogeneous_of_bounded_polynomial ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, mem_polar_cone_1 y := by
  have hU := Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.uniformization_orbit_matrix ι g s
  obtain ⟨K, hK, hmem, hN⟩ := Ari_102.PrimeLocalAnalysis.exists_pairing_cone_subset_polar (Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hU).2
    (x := fun l : s => x (ResidueLinearAlgebra.exists_homogeneous_of_bounded_polynomial ι g l)) fun l =>
      ⟨hx.preserved_under_nonneg_shift _ (Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.uniformization_of_reindexed_orbit ι g l),
        Ari_102.PrimeLocalAnalysis.Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv (Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.uniformization_of_reindexed_orbit ι g l)⟩
  exact ⟨K, hK, fun l hl => hmem ⟨l, hl⟩, hN⟩

theorem span_eq_implies_subspace_eq (hx : ControlledMovingFrame x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (exists_fraction_of_adjoin_eq g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (Fact.out : p.Prime).one_lt⟩
  obtain ⟨i, M, hM, height_bihomogeneous_le⟩ := projective_matrix_descent e
  have coe : ∀ (K : Set W.M.F), AdditivePairingCone K → ∀ (g : fib_100 p j) (t : Finset ℕ),
      (∀ l ∈ t, x (exists_homogeneous_of_bounded_polynomial ι g l) ∈ K) →
      (prime_power_fiber_scaling_finset_sum t fun l => x (exists_homogeneous_of_bounded_polynomial ι g l)) = prime_power_fiber_scaling_finset_sum Finset.univ fun l : t => x (exists_homogeneous_of_bounded_polynomial ι g l) := by
    intro K hK g t hm
    have ht : (Finset.univ : Finset t).map (Function.Embedding.subtype _) = t :=
        Finset.attach_map_val
    conv_lhs => rw [← ht]
    exact hK.sum_character_map _ fun l _ => hm l l.2
  obtain ⟨K, hK, hmem, -⟩ := exists_polar_cone_witness hx.equivariant_filtration_assignment_of_approx ι g s
  obtain ⟨K', hK', h_loc_11548, -⟩ := exists_polar_cone_witness hx.equivariant_filtration_assignment_of_approx ι g' s'
  unfold V
  rw [coe K hK g s hmem, coe K' hK' g' s' h_loc_11548]
  have is_unit_of_matrix_base_change : (Finset.univ : Finset s).map i.toEmbedding = Finset.univ := Finset.map_univ_equiv i
  rw [← is_unit_of_matrix_base_change, hK'.sum_character_map i.toEmbedding (u := fun l : s' => x (exists_homogeneous_of_bounded_polynomial ι g' l)) fun l _ =>
      h_loc_11548 _ (i l).2]
  have hE : ∀ α : s, exists_homogeneous_of_bounded_polynomial ι g' ↑(i α) = polynomial_expression_bound_map_of_monomials (M α) fun β : s => exists_homogeneous_of_bounded_polynomial ι g ↑β := by
    intro α
    show gram_form_eq_quadratic_of_sum _ ι ((g' : weighted_polynomial_submodule_of_lattice_pairs p j ≃ₗ[ZMod (p ^ (j + 1))] weighted_polynomial_submodule_of_lattice_pairs p j) (Finsupp.single (↑(i α)) 1)) = _
    rw [height_bihomogeneous_le α, gram_form_linear_fraction_expansion]
  simp only [Equiv.coe_toEmbedding, hE]
  exact (sum_character_generators_eq hx (uniformization_orbit_matrix ι g s) hM).symm

theorem generated_space_eq (hx : ControlledMovingFrame x m) (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := by
  exact Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.span_eq_implies_subspace_eq hx (Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.generated_orbit_image_bound hg).symm

theorem filtration_mem_polar (hx : EquivariantFiltrationAssignment x) : mem_polar_cone_1 (V ι x g s) :=
  let ⟨_, hK, hmem, hN⟩ := Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.exists_polar_cone_witness hx ι g s
  hN _ (Ari_102.PrimeLocalAnalysis.BoxCone.prime_power_fiber_scaling_finset_sum ⟨hK.zero, hK.smul, hK.box⟩ hmem)

theorem mem_reindexed_fiber (hx : Eqv x) : V ι x g s ∈ reindexed_fiber_set W ι g := by
  exact BoxCone.prime_power_fiber_scaling_finset_sum box_cone_of_prime_family fun l _ => mem_reindexed_fiber_of_bounded (Eqv.exists_base_coordinates_of_galois_stable_line hx (uniformization_of_reindexed_orbit ι g l))

theorem subspace_pairing_eq_orbit_pairing (hx : EquivariantFiltrationAssignment x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : bou_100 (exists_homogeneous_of_bounded_polynomial ι g i) u) :
    matrix_family_bilinear_form (V ι x g s) u = matrix_family_bilinear_form (x (exists_homogeneous_of_bounded_polynomial ι g i)) u := by
  classical
  obtain ⟨K, hK, hmem, hN⟩ := exists_polar_cone_witness hx ι g s
  set f : ℕ → W.M.F := fun l => x (exists_homogeneous_of_bounded_polynomial ι g l)
  set Z := fun ω (l : s.erase i) => exists_homogeneous_of_bounded_polynomial ι g l ω
  have hfix : ∀ l, bou_100 (exists_homogeneous_of_bounded_polynomial ι g l) (f l) := fun l => Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv (uniformization_of_reindexed_orbit ι g l)
  have h_loc_11955 : observable_relation (exists_homogeneous_of_bounded_polynomial ι g i) fun ω (l : ({i} : Finset ℕ)) => exists_homogeneous_of_bounded_polynomial ι g l ω :=
    fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have h_mem_588 : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (s.erase i) f) :=
    hN _ (BoxCone.prime_power_fiber_scaling_finset_sum ⟨hK.zero, hK.smul, hK.box⟩ fun l hl => hmem l (Finset.mem_of_mem_erase hl))
  have key := (polar_cone_of_indep (Z := Z) (orbit_matrix_reindex ι g
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s)))
    h_mem_588 (fun _ _ => (bilinear_form_zero_left _).le) (by rwa [MetricCone.box_zero_eq_top])
    (BoxCone.prime_power_fiber_scaling_finset_sum (box_cone_and_is_closed_of_bounded_parameters Z).1 fun l hl => bou_100.mono (hfix l) fun _ _ e => congrFun e ⟨l, hl⟩)
    (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (bou_100.mono (hfix i) h_loc_11955) (bou_100.mono hu h_loc_11955)).2.1
  have hV : V ι x g s = f i ⊞₂ prime_power_fiber_scaling_finset_sum (s.erase i) f := by
    change prime_power_fiber_scaling_finset_sum s f = _
    conv_lhs => rw [← Finset.insert_erase hi]
    exact uniformized_polar_family_bound hK (Finset.notMem_erase i s) fun l hl => hmem l (Finset.insert_erase hi ▸ hl)
  rw [hV, MetricCone.binary_sum_comm]
  simpa [MetricCone.zero_box_add_1, MetricCone.bilinear_form_zero_right] using key

theorem weighted_pairing_eq_total_mul (hx : ControlledMovingFrame x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    matrix_family_bilinear_form (V ι x g s) (reindexed_weighted_element W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.prime_power_scaling_reindex ι g β).independent_sum_matrix_estimate _ (mem_reindexed_fiber hx.equivariant_filtration_assignment_of_approx.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  have hu := Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.uniformization_of_reindexed_orbit ι g l
  rw [Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is.top (Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.reindexed_orbit_condition ι g l),
    Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.subspace_pairing_eq_orbit_pairing hx.equivariant_filtration_assignment_of_approx (hβ hl) (Ari_102.PrimeLocalAnalysis.bounded_parameter_set_of_loc hu.1),
        MetricCone.matrix_family_pairing_comm, hx.mass _ hu]

theorem reindexed_weighted_sum_single : reindexed_weighted_element W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (witt_lift_matrix_condition W) g s := by
  have hs : (∑ l ∈ s, Finsupp.single l (1 : ℝ)).support = s := by
    ext l; by_cases hl : l ∈ s <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  unfold reindexed_weighted_element V; rw [hs]
  refine finset_sum_character_congr_1 fun l hl => ?_
  have h1 : (∑ l' ∈ s, Finsupp.single l' (1 : ℝ)) l = 1 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  have h2 := valuation_matrix_smul_2 (W := W) (ι := ι) (g := g) l 1
  rw [NNReal.coe_one, one_smul, fiber_nilpotent_generator_bound] at h2
  rw [h1, h2]

theorem sum_character_add_reindex (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) {A B : ℕ → characteristic_locus → ZMod (p ^ (j + 1))}
    (h : siegel_uniformization_1 (exi_114 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (prime_power_fiber_scaling_finset_sum s fun l => x (A l)) ⊞₂ (prime_power_fiber_scaling_finset_sum s fun l => y (B l)) = prime_power_fiber_scaling_finset_sum s fun l => x (A l)
        ⊞₂ y (B l) := by
  let Z : s ⊕ s → characteristic_locus → ZMod (p ^ (j + 1)) := Sum.elim (fun l => A l) fun l => B l
  have int_109 : siegel_uniformization_1 fun ω i => Z i ω := by
    have := h.comp (uniform_fibers_of_equiv (Equiv.sumArrowEquivProdArrow s s (ZMod (p ^ (j + 1)))).symm)
    convert this using 1; funext ω i; cases i <;> rfl
  obtain ⟨map_zeta_ratio, h_loc_5685⟩ := joint_iff_marginals_and_independence.1 int_109
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar h_loc_5685 (x := Sum.elim (fun l : s => x (A l)) fun l : s => y
      (B l)) fun i => by
    cases i with
    | inl l => exact ⟨hx.preserved_under_nonneg_shift _ (map_zeta_ratio (.inl l)), Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv (map_zeta_ratio (.inl l))⟩
    | inr l => exact ⟨hy.preserved_under_nonneg_shift _ (map_zeta_ratio (.inr l)), Eqv.exists_base_coordinates_of_galois_stable_line hy.eqv (map_zeta_ratio (.inr l))⟩
  exact (hK.pair_finset_sum (fun l hl => hmem (.inl ⟨l, hl⟩)) fun l hl => hmem (.inr ⟨l, hl⟩)).symm

theorem moving_frame_sum_eq (hx : ControlledMovingFrame x m) {τ : residue_coordinate_space} (hτ : is_admissible_residue_configuration (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V even_embedding x 1 (Finset.range d) ⊞₂ witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) =
      V scale_embedding x 1 (Finset.range d) ⊞₂ witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have one : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p j) d := ⟨fun _ _ => rfl, fun l hl i hi => by
    have := Finsupp.support_single_subset hi
    simp_all⟩
  have h_loc_11723 : ∀ (ι : ℕ ↪ ℕ) l, exists_homogeneous_of_bounded_polynomial ι (1 : fib_100 p j) l = exists_geometric_bound_of_generators (p ^ (j + 1)) (ι l) := fun ι l =>
      gram_single_eq ι l
  have hF : witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) = V even_embedding (witt_lift_matrix_condition W : ReductionCompatible W (j + 1)) (1 : fib_100 p j)
      (Finset.range d) := by
    rw [← reindexed_weighted_sum_single, (sum_single_eq_coordinate one).1]
  have h_loc_10963 := finite_group_coordinate_comparison (scaled_embedding_family_bound (effective_bound_of_prime_power_window p j) (Finset.range d))
  have h_loc_1744 := siegel_uniformization_unit_shear h_loc_10963
  rw [hF]
  unfold V
  rw [smul_finset_sum_character_1, finset_sum_character_congr_1 fun l hl => by
    rw [hx.equivariant_filtration_assignment_of_approx.eqv τ _ (uniformization_of_reindexed_orbit even_embedding 1 l), h_loc_11723, (hτ.2 l hl).1,
      show (fun ω => exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding l) ω + exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding l) ω) =
        fun ω => exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding l) ω + exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding l) ω from funext fun ω =>
            add_comm _ _]]
  simp only [h_loc_11723]
  rw [sum_character_add_reindex hx.equivariant_filtration_assignment_of_approx equivariant_valuation_assignment (A := fun l ω => exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding l) ω + exists_geometric_bound_of_generators
      (p ^ (j + 1)) (even_embedding l) ω)
      (B := fun l => exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding l)) h_loc_1744,
    sum_character_add_reindex hx.equivariant_filtration_assignment_of_approx equivariant_valuation_assignment (A := fun l => exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding l))
        (B := fun l => exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding l)) h_loc_10963]
  refine finset_sum_character_congr_1 fun l hl => hx.indicator_transform_le_smul _ _ ?_
  exact h_loc_10963.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom _ ⟨l, hl⟩).prodMap
      (Pi.evalAddMonoidHom _ ⟨l, hl⟩))
    fun v => ⟨(fun _ => v.1, fun _ => v.2), rfl⟩)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
