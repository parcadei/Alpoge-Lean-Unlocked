import P.ExistsBoundedRationalWitness_M16658

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.K.IntermediateFieldValuation_4
open IntermediateField ValuedFieldExtensions_6 UniformBounds_1 GT Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J root_coordinate_subspace root_coordinate_subspace.ValuedFieldMatrix Classical
open Fintype (card)
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] {n q : ℕ}
theorem valuation_bound_of_derivation_basis_1 [CharZero Ω] (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (finite_bound_of_analytic_condition : etale_solution_closure_laws) {z : Fin n → R} {D : Fin n → Derivation Ω R R} (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) {O : ValuationSubring R} (o : DualDerivationBasis Ω O) {m a : ℕ} (m0 : 0 < m) (am : a ≤ m) {g : R}
    (h : ∀ π, siegel_uniformization_1 O π → EtaleSolution D O m (g * π ^ (m - a)) 1) : ∃ (π : R) (u : Fin n → R), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g / π ^ a) ≤ O.valuation ((eval_complexity_bound D u / ∏ j, u j) ^ m) := by
  rcases dvd_of_locally_bounded_ratio Ω R exists_valuation_comparison_family.fg _ z D exists_valuation_comparison_family O o with d | ⟨u, i, d, un⟩
  · have := o.1
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨β, -, h_ne_zero_720, e⟩ := exists_valuation_eq_height (fun _ : Unit => g / π ^ a) O
    obtain ⟨u, hu, l⟩ := d β
    rw [one_mul, pow_one, e] at l
    have l1 := (one_le_height _ O).trans l
    have u0 : ∏ j, u j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ z => by
      rw [eval_complexity_bound, Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [z]] at l1
      simp at l1
    have exists_square_decomposition_of_quartic : O.valuation (eval_complexity_bound D u) ≤ O.valuation (eval_complexity_bound D u / ∏ j, u j) := by
      rw [map_div₀, le_div_iff₀ (O.valuation.pos_iff.2 u0)]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => hu j))
    refine ⟨π, u, by simpa using hπ.ne_zero, (O.valuation_lt_one_iff π).1 hπ.not_isUnit, ((log_height_le_of_comparison (fun _ : Unit => g / π ^ a) O ()).trans (l.trans exists_square_decomposition_of_quartic)).trans ?_⟩
    rw [map_pow]
    exact le_self_pow₀ (l1.trans exists_square_decomposition_of_quartic) m0.ne'
  · have l := ((finite_bound_of_analytic_condition Ω R exists_valuation_comparison_family.fg _ z D exists_valuation_comparison_family O o).2.1 u i m _ 1 d un).1 (h _ un)
    have e : O.valuation (∏ j, u j) = O.valuation (u i) := by
      rw [map_prod, Finset.prod_eq_single i (fun j _ n => by simpa using d.2.2 (.X j) (MvPolynomial.X_ne_zero j) (by simpa using n.symm)) (by simp)]
    refine ⟨u i, u, un.1, un.2.1, ?_⟩
    rw [map_pow, map_div₀ _ (eval_complexity_bound D u), e, div_pow, le_div_iff₀ (pow_pos (O.valuation.pos_iff.2 un.1) m), ← map_pow, ← map_mul]
    rw [one_mul] at l
    convert l using 2
    rw [pow_sub₀ _ un.1 am]; ring
variable (Ω) in
def exists_fixed_tripotent_of_idempotent (y : Fin q → R) (μ : ValuationSubring R → ℕ) : filtered_power_submodule Ω R := fun _ L _ _ e O => if ∀ i j, e i (y j) ∈ O then 1 else
  sInf {c | c ≠ 0 ∧ ∃ i, DualDerivationBasis Ω (O.comap (e i : R →+* L)) ∧ (¬ ∀ j, e i (y j) ∈ O) ∧ μ (O.comap (e i : R →+* L)) = c}
variable {y : Fin q → R} {μ : ValuationSubring R → ℕ}
theorem valuation_realization_apply (h : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (O : ValuationSubring R) (o : DualDerivationBasis Ω O) : (exists_fixed_tripotent_of_idempotent Ω y μ).tendsto_of_flat_valuation_transfer O = μ O := by
  by_cases a : ∀ j, y j ∈ O
  · rw [h O a]; exact if_pos fun _ => a
  refine (if_neg fun b => a (b ())).trans ?_
  change sInf {c | c ≠ 0 ∧ ∃ _ : Unit, DualDerivationBasis Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = _
  by_cases z : μ O = 0
  · rw [z, Nat.sInf_eq_zero]
    exact .inr (eq_empty_of_forall_notMem fun c ⟨c0, _, _, _, e⟩ => c0 e.symm)
  · rw [show {c | c ≠ 0 ∧ ∃ _ : Unit, DualDerivationBasis Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = {μ O} from
      subset_antisymm (fun c ⟨_, _, _, _, e⟩ => e.symm) (by rintro _ rfl; exact ⟨z, (), o, a, rfl⟩), csInf_singleton]
theorem exists_common_exceptional_integer (O : ValuationSubring R) : uniform_polynomial_criterion {none} O.valuation (Option.elim · 1 y) ↔ ∀ j, y j ∈ O := by
  simp [uniform_polynomial_criterion, Option.forall, O.valuation_le_one_iff]
theorem exists_bounded_rational_witness (valuation_estimate_of_uniform_bounds : valuation_units_for_representation_family) (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : etale_solution_closure_laws) (intermediate_valuation_condition_holds_4 : intermediate_valuation_condition_7) [Algebra DynamicalSetting_1.base_field Ω] [Algebra DynamicalSetting_1.base_field R] [IsScalarTower DynamicalSetting_1.base_field Ω R] {d : ℕ} {t : Fin d → Ω} {z : Fin n → R}
    {D : Fin n → Derivation Ω R R} (tb : IsTranscendenceBasis DynamicalSetting_1.base_field t) (co : OrthogonalTripotentDecomposition z D) (h1 : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (definable_vector_combination : TorsionUniformization_1 D μ) : DerivationEmbeddingInvariance DynamicalSetting_1.base_field (exists_fixed_tripotent_of_idempotent Ω y μ) t z D := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero DynamicalSetting_1.base_field Ω
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ⟨q, y, fun O _ h => if_pos fun _ => h⟩, fun l x => ?_, fun m m0 r g hg => ?_⟩
  · refine @if_congr ℕ _ _ (propDecidable _) (propDecidable _) _ _ _ _ (e.surjective.forall (p := fun i => ∀ j, e' i (y j) ∈ O.comap (α : L →+* L'))).symm rfl (congrArg sInf (Set.ext fun c => and_congr_right' ?_))
    exact (e.surjective.exists (p := fun i => DualDerivationBasis Ω ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) ∧ (¬ ∀ j, e' i (y j) ∈ O.comap (α : L →+* L')) ∧
      μ ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) = c)).symm
  · obtain ⟨m, m0, g, symmetric_shear_conjugation, h⟩ := definable_vector_combination l x
    exact ⟨m, m0, g, symmetric_shear_conjugation, fun a ha => ⟨fun O o => by rw [valuation_realization_apply h1 O o]; exact (h a ha).1 O o, (h a ha).2⟩⟩
  choose U T h using fun i => valuation_estimate_of_uniform_bounds Ω R n z D ⟨co.fg, co.tb, Matrix.ext fun a b => (co.dual a b).trans (by simp [Matrix.one_apply])⟩ _ {none} (Option.elim · 1 y) ⟨none, rfl, one_ne_zero⟩ m m0 (g i)
    (((intermediate_valuation_condition_holds_4 Ω R co.fg _ z D co _ m _).2.2 _ (hg i).1).2.1 _ _ fun O => ⟨le_rfl, by
      by_cases a : ∀ j, y j ∈ O
      · have e1 : (exists_fixed_tripotent_of_idempotent Ω y μ).tendsto_of_flat_valuation_transfer O = 1 := if_pos fun _ => a
        have e2 : (exists_bounded_conjugate_cocharacter Ω {none} (Option.elim · 1 y)).tendsto_of_flat_valuation_transfer O = 1 := if_pos fun _ => (exists_common_exceptional_integer O).2 a
        omega
      · exact .inl (if_neg fun b => a ((exists_common_exceptional_integer O).1 (b ())))⟩) (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin d) * m + m, fun L _ _ _ _ e _ K D' exists_valuation_comparison_family O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := exists_valuation_eq_height (algebraMap Ω L ∘ b) O
  have H1 := one_le_height (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ UniformBounds_1.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact log_height_le_of_comparison (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ UniformBounds_1.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (exists_valuation_comparison_family.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have cr := fun (u : I → Fin n → R) (g : I → L) => exists_quartic_duplication_matrix exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd exists_valuation_comparison_family o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (eval_complexity_bound D (u i))) g
    (by have block_diagonal_adjoint := (UniformBounds_1.ValuedSubspace.bal_100 tb co e exists_valuation_comparison_family.dual).2.2 t u; rwa [dg, Matrix.det_one, one_mul] at block_diagonal_adjoint) fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩
  have hg' : ∀ i, O.valuation (e i (g (K i))) ≤ UniformBounds_1.ht (algebraMap Ω L ∘ b) O * O.valuation (e i (eval_complexity_bound D (u i)) / ∏ b, e i (u i b)) ^ m := fun i => by
    have r := ValuedFieldMatrix.trdeg_of_independent_coordinate_polynomials (e i) O H1 (hT _) (hu i)
    rwa [euler_derivation_extension, map_div₀, map_prod] at r
  obtain ⟨a, a'⟩ := cr u (fun i => e i (g (K i))) hg'
  have k : EtaleSolution D' O m (_ * π ^ (m - m ⌈/⌉ (if ∀ i j, e i (y j) ∈ O then 1 else 0 : ℕ))) _ := exists_rescaled_parameter_bounds p hβ H1 a fun h1 of => a' h1 fun i c => separates_of_inseparable_comparison (e i : R →+* L) O (hu' i (fun c m =>
    (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))) ((exists_common_exceptional_integer _).2 (of i)) c)
  by_cases c1 : ∀ i j, e i (y j) ∈ O
  · rw [if_pos c1] at k
    rwa [show exists_fixed_tripotent_of_idempotent Ω y μ I L e O = 1 from if_pos c1]
  rw [if_neg c1] at k
  by_cases c2 : exists_fixed_tripotent_of_idempotent Ω y μ I L e O = 0
  · rwa [c2]
  obtain ⟨i, bounded_complexity_of_uniform_implication, e0⟩ : ∃ i, DualDerivationBasis Ω (O.comap (e i : R →+* L)) ∧ μ (O.comap (e i : R →+* L)) = exists_fixed_tripotent_of_idempotent Ω y μ I L e O := by
    rw [exists_fixed_tripotent_of_idempotent, if_neg c1] at c2 ⊢
    obtain ⟨-, i, a, -, b⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero c2))
    exact ⟨i, a, b⟩
  have am : m ⌈/⌉ exists_fixed_tripotent_of_idempotent Ω y μ I L e O ≤ m := (ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero c2)).2 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero c2))
  obtain ⟨ϖ, w, h_ne_zero_341, h_arg_9419, hw⟩ := valuation_bound_of_derivation_basis_1 dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition co bounded_complexity_of_uniform_implication m0 am (g := g (K i)) (by rw [← e0, ← valuation_realization_apply h1 _ bounded_complexity_of_uniform_implication]; exact (hg _).1 _ bounded_complexity_of_uniform_implication)
  generalize m ⌈/⌉ exists_fixed_tripotent_of_idempotent Ω y μ I L e O = s at am hw
  have evr_100 := (cr (Function.update u i w) (Function.update (fun i => e i (g (K i))) i (e i (g (K i) / ϖ ^ s))) fun j => by
    by_cases matrix_factor_eq_of_mul_eq : j = i
    · subst matrix_factor_eq_of_mul_eq
      rw [ValuedFieldMatrix.power_series_map_of_derivations, map_pow, map_pow, map_div₀ _ (eval_complexity_bound D w), map_prod] at hw
      simp only [Function.update_self]
      exact hw.trans (le_mul_of_one_le_left' H1)
    · simp only [Function.update_of_ne matrix_factor_eq_of_mul_eq]
      exact hg' j).1
  have blm_100 : O.valuation (e i ϖ) ≤ O.valuation π := p.2.2 _ (not_le.1 fun l => h_arg_9419.not_ge (by
    rw [← map_one (O.comap (e i : R →+* L)).valuation, ValuedFieldMatrix.power_series_map_of_derivations, map_one, map_one]; exact l))
  have def_100 := evr_100.smul (g' := (e i ϖ / π) ^ s) (γ' := UniformBounds_1.ht (algebraMap Ω L ∘ b) O ^ (card I + card (Fin d) * m + m)) ((mul_le_of_le_one_left' (by
    rw [map_pow, map_div₀]; exact pow_le_one' (div_le_one_of_le₀ blm_100 zero_le) _)).trans (pow_le_pow_right' H1 (Nat.le_add_right _ _)))
  convert def_100 using 1
  have := (map_ne_zero (e i)).2 h_ne_zero_341
  have := p.1
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, pow_sub₀ _ p.1 am, map_div₀, map_pow, div_pow]
  field_simp
end ProjectiveVarieties_1.K.IntermediateFieldValuation_4
