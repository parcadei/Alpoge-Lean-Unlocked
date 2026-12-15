import P.NumberFieldCoordinateConditions_M69038
set_option autoImplicit false

namespace UniformBounds_1.RestrictedValuations.SiegelGeneratorStep
open IntermediateField Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_6 Submodule
variable {k Ω L S σ τ κ : Type} [Field k] [Field Ω] [Field L] [Field S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {O : ValuationSubring L} {φ : O →+* S}
def ReductionCompatible (φ : O →+* S) (a : L) (b : S) : Prop := ∃ h, φ ⟨a, h⟩ = b
namespace ReductionCompatible
variable {a a' : L} {b b' : S}
theorem mul (p : ReductionCompatible φ a b) (q : ReductionCompatible φ a' b') : ReductionCompatible φ (a * a') (b * b') := ⟨mul_mem p.1 q.1, (map_mul φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem add (p : ReductionCompatible φ a b) (q : ReductionCompatible φ a' b') : ReductionCompatible φ (a + a') (b + b') := ⟨add_mem p.1 q.1, (map_add φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem pow (p : ReductionCompatible φ a b) (n : ℕ) : ReductionCompatible φ (a ^ n) (b ^ n) := ⟨pow_mem p.1 n, (map_pow φ ⟨a, p.1⟩ n).trans (congrArg (· ^ n) p.2)⟩
theorem linear_differential_operator_identity (n : ℕ) : ReductionCompatible φ n n := ⟨natCast_mem O n, map_natCast φ n⟩
theorem tendsto_of_flat_valuation_transfer : ReductionCompatible φ 1 1 := ⟨one_mem O, map_one φ⟩
theorem witt_filtration_finset_prod {ι : Type} [Fintype ι] {f : ι → L} {g : ι → S} (h : ∀ i, ReductionCompatible φ (f i) (g i)) : ReductionCompatible φ (∏ i, f i) (∏ i, g i) :=
  Finset.prod_hom_rel tendsto_of_flat_valuation_transfer fun i _ _ => (h i).mul
theorem det {m : Matrix σ σ L} {m' : Matrix σ σ S} (h : ∀ i j, ReductionCompatible φ (m i j) (m' i j)) : ReductionCompatible φ m.det m'.det := by
  have e : O.subtype (Matrix.of fun i j => (⟨m i j, (h i j).1⟩ : O)).det = m.det := O.subtype.map_det _
  exact e ▸ ⟨Subtype.property _, (φ.map_det _).trans (congrArg _ (Matrix.ext fun i j => (h i j).2))⟩
variable [IsLocalHom φ]
theorem val (p : ReductionCompatible φ a b) (n : b ≠ 0) : O.valuation a = 1 := (O.valuation_eq_one_iff ⟨a, p.1⟩).1 (.of_map φ _ (p.2.trans_ne n).isUnit)
theorem exi_104 (p : ReductionCompatible φ a b) (n : b ≠ 0) : ReductionCompatible φ a⁻¹ b⁻¹ := by
  have m : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, p.val n, inv_one])
  have q := p.mul (⟨m, rfl⟩ : ReductionCompatible φ a⁻¹ _)
  rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).1 ((p.val n).trans_ne one_ne_zero))] at q
  exact ⟨m, eq_inv_of_mul_eq_one_right (q.2.symm.trans (map_one φ))⟩
theorem mab_100 (p : ReductionCompatible φ a b) (h : O.valuation (a' - a) < 1) : ReductionCompatible φ a' b := by
  have m := (O.valuation_le_one_iff _).1 h.le
  simpa using add (⟨m, by_contra fun n => h.ne (val ⟨m, rfl⟩ n)⟩ : ReductionCompatible φ (a' - a) 0) p
end ReductionCompatible

theorem eval_sum_elim_eq_algebra_map_mul (e : κ ↪ σ) (m : Matrix σ σ S) (h : ∀ a, ∀ b ∉ range e, m a b = if a = b then 1 else 0) : m.det = (m.submatrix e e).det := by
  classical
  rw [Matrix.twoBlockTriangular_det' m (· ∈ range e) fun i p j q => (h i j q).trans (ite_eq_right fun z : i = j => q (z ▸ p)),
    show Matrix.toSquareBlockProp m (fun i => ¬ i ∈ range e) = 1 from Matrix.ext fun a b => (h _ _ b.2).trans (if_congr Subtype.ext_iff.symm rfl rfl),
    Matrix.det_one, mul_one]
  let := Subtype.fintype (· ∈ range e)
  exact (Matrix.det_submatrix_equiv_self (Equiv.ofInjective e e.2) (Matrix.toSquareBlockProp m (· ∈ range e))).symm
variable [Algebra Ω L] {D : κ → Derivation Ω L L}
theorem homogeneous_eval_scale (μ : L) (ξ : κ → L) : exists_auxiliary_polynomial_degree_bound (D ·) (fun o => μ * o.elim 1 ξ) = μ ^ (Fintype.card κ + 1) * eval_complexity_bound D ξ := by
  have e : exists_auxiliary_polynomial_degree_bound (D ·) (·.elim 1 ξ) = eval_complexity_bound D ξ := eval_sum_elim_eq_algebra_map_mul .some _ fun a b n => by
    cases b with
    | none => cases a <;> simp
    | some b => exact (n ⟨b, rfl⟩).elim
  rw [← e, ← Fintype.card_option, exists_auxiliary_polynomial_degree_bound, exists_auxiliary_polynomial_degree_bound, ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (·.elim 0 fun a => D a μ / μ) none rfl fun a b => ?_
  cases a with
  | none => simp
  | some a =>
    simp only [Matrix.of_apply, Option.elim_some, Option.elim_none, Matrix.smul_apply, Derivation.leibniz, smul_eq_mul]
    rw [← mul_assoc, div_mul_cancel_of_imp fun z => by rw [z, map_zero], mul_comm (D a μ)]
section
variable {m : ℕ} {g : L} {γ γ' : O.ValueGroup}
theorem scaled_from_cols_weight_le (h : EtaleSolution D O m g γ) (a : L) (l : O.valuation a * γ ≤ γ') : EtaleSolution D O m (a * g) γ' := h.imp fun _ u => ⟨u.1, (map_mul _ _ _).trans_le
  ((mul_le_mul_right u.2 _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left l _)))⟩
theorem semiconj_complexify_pow (h : EtaleSolution D O m g γ) {a : L} (l : a ∈ O) : EtaleSolution D O m (a * g) γ := scaled_from_cols_weight_le h a (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 l))
theorem frobenius_semilinear_generation (h : EtaleSolution D O m g γ) (o : Over Ω O) : ∀ g' ∈ span Ω {g}, EtaleSolution D O m g' γ := fun _ p =>
  (mem_span_singleton.1 p).elim fun c e => e ▸ (Algebra.smul_def c g).symm ▸ semiconj_complexify_pow h (o c)
theorem homogeneous_relations_change_basis {D' : κ → Derivation Ω L L} {J : L} (c : ∀ v, eval_complexity_bound D' v = J * eval_complexity_bound D v) : EtaleSolution D' O m g γ ↔ EtaleSolution D O m g (γ * O.valuation J ^ m) :=
  exists_congr fun v => and_congr_right fun _ => by rw [c, map_mul, mul_pow, mul_assoc]
variable [CharZero Ω] (finite_bound_of_analytic_condition : etale_solution_closure_laws) {y : κ → L} (f : OrthogonalTripotentDecomposition y D) (d : DualDerivationBasis Ω O)
include finite_bound_of_analytic_condition f d
theorem etale_solution_of_option_family {x : Option κ → L} (h : ∀ o, EtaleSolution D O m (x o) γ) : EtaleSolution D O ((Fintype.card κ + 1) * m + 1) (exists_auxiliary_polynomial_degree_bound (D ·) x) (γ ^ (Fintype.card κ + 1)) := by
  obtain ⟨o, homogeneous_relation_matrix⟩ := Finite.exists_max fun o => O.valuation (x o)
  have e : x ∘ Equiv.swap none o = fun b => x o * b.elim 1 fun a => x (Equiv.swap none o (some a)) / x o := funext fun b => by
    cases b with
    | none => simp
    | some a => exact (mul_div_cancel_of_imp' fun z => (Valuation.zero_iff _).1 (le_zero_iff.1 ((homogeneous_relation_matrix _).trans_eq (by rw [z, map_zero])))).symm
  have q : exists_auxiliary_polynomial_degree_bound (D ·) x = (Equiv.Perm.sign (Equiv.swap none o) : ℤ) * exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ Equiv.swap none o) :=
    (congrArg Matrix.det (Matrix.ext fun a b => by simp)).trans (Matrix.det_permute' (Equiv.swap none o) _)
  rw [q, e, homogeneous_eval_scale, ← mul_one (γ ^ _)]
  refine semiconj_complexify_pow (((finite_bound_of_analytic_condition Ω L f.fg κ y D f O d).2.2 _ _ _ ((h o).imp fun _ u => ⟨u.1, ?_⟩)).2.1 1 _ 1 ⟨_, fun a => (O.valuation_le_one_iff _).1
    ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (homogeneous_relation_matrix _) zero_le)), by rw [one_mul, pow_one]⟩) (intCast_mem O _)
  rw [map_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left' u.2 _
omit [Fintype κ] finite_bound_of_analytic_condition d in
theorem exists_local_analytic_test : FiniteDimensional (adjoin Ω (range y)) L ∧ Algebra.IsSeparable (adjoin Ω (range y)) L := by
  have := f.tb.isAlgebraic_field
  have := fg_top_iff.1 f.fg
  have := Algebra.EssFiniteType.of_comp Ω (adjoin Ω (range y)) L
  exact ⟨Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
theorem coordinate_pow_mem_of_homogeneous_system {i : κ} (v : is_valuation_minimal Ω O y i) (u : siegel_uniformization_1 O (y i)) (h : EtaleSolution D O 1 g (O.valuation (y i)⁻¹)) : y i * g ∈ O := by
  rw [(finite_bound_of_analytic_condition Ω L f.fg κ y D f O d).2.1 y i _ _ _ v u, show eval_complexity_bound D y = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_inv₀,
    le_inv_mul_iff₀ ((Valuation.pos_iff _).2 u.1), map_one, one_pow, ← map_mul] at h
  exact (O.valuation_le_one_iff _).1 h
end

theorem hypersurface_bound_of_jacobian {ι : Type} [Algebra k L] (N : Set L) (N' : Submodule k L) (gen : ∀ A ∈ N, ∀ ξ : κ → L, (∀ o : Option κ, (A * ∏ a, ξ a) * o.elim 1 ξ ∈ N) → A * eval_complexity_bound D ξ ∈ N')
    {x : ι → L} {ρ : L} {c : ℕ} (h : ∀ g ∈ map_aeval_eq_zero_of_ker_le k x ^ (c + Fintype.card κ + 1), ρ * g ∈ N) : ∀ g ∈ directional_polynomial_function_condition k (D ·) x * map_aeval_eq_zero_of_ker_le k x ^ c, ρ * g ∈ N' := by
  refine (mul_le (P := N'.comap (LinearMap.mulLeft k ρ))).2 fun a p b q =>
    (span_le (p := (N'.comap (LinearMap.mulLeft k ρ)).comap (LinearMap.mulRight k b))).2 (range_subset_iff.2 fun I => ?_) p
  show ρ * (exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ I) * b) ∈ N'
  have mm : ∀ (J : κ → ι) o, ρ * (b * (∏ a, x (J a)) * x o) ∈ N := fun J o => h _ (by
    rw [pow_succ, pow_add, ← Finset.card_univ, ← Finset.prod_const]
    exact mul_mem_mul (mul_mem_mul q (Finset.prod_hom_rel (r := fun a (U : Submodule k L) => a ∈ U) (one_le.1 le_rfl)
      fun a _ _ => mul_mem_mul (subset_span ⟨J a, rfl⟩))) (subset_span ⟨o, rfl⟩))
  by_cases z : x (I none) = 0
  · rw [show exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ I) = 0 from Matrix.det_eq_zero_of_column_eq_zero none fun a => by cases a <;> simp [z], zero_mul, mul_zero]
    exact zero_mem _
  obtain ⟨ξ, e⟩ : ∃ ξ : κ → L, ∀ o, x (I o) = x (I none) * o.elim 1 ξ :=
    ⟨fun a => x (I (some a)) / x (I none), Option.forall.2 ⟨(mul_one _).symm, fun a => (mul_div_cancel₀ _ z).symm⟩⟩
  rw [show x ∘ I = _ from funext e, homogeneous_eval_scale]
  convert gen _ (mm (fun _ => I none) (I none)) ξ fun o => ?_ using 1
  · rw [Finset.prod_const, Finset.card_univ]
    ring
  · convert mm (fun a => I (some a)) (I o) using 1
    rw [e o, Finset.prod_congr rfl fun a _ => e (some a), Finset.prod_mul_distrib]
    simp only [Option.elim_some]
    ring

variable [Algebra k L] [Algebra k S]
theorem prime_degree_bounds_map_cast_int_matrix (c : ∀ c : k, ReductionCompatible φ (algebraMap k L c) (algebraMap k S c)) {M : Submodule k L} (f : M.FG) {π : L} (h : ∀ g ∈ M, π * g ∈ O) :
    ∃ N : Submodule k S, N.FG ∧ ∀ b, b ∈ N ↔ ∃ g ∈ M, ReductionCompatible φ (π * g) b := by
  have := Module.Finite.iff_fg.2 f
  let ψ : M →ₗ[k] S := ⟨⟨fun g => φ ⟨_, h g g.2⟩, fun a b => (congrArg φ (Subtype.ext (mul_add π _ _))).trans (map_add φ _ _)⟩, fun a g =>
    (congrArg φ (Subtype.ext ((mul_smul_comm a π g.1).trans (Algebra.smul_def _ _)))).trans (((c a).mul ⟨h g g.2, rfl⟩).2.trans (Algebra.smul_def _ _).symm)⟩
  exact ⟨LinearMap.range ψ, Module.Finite.iff_fg.1 inferInstance, fun b => ⟨fun ⟨g, e⟩ => ⟨g, g.2, _, e⟩, fun ⟨g, m, _, e⟩ => ⟨⟨g, m⟩, e⟩⟩⟩
variable (k φ) in
def valuation_coordinate_condition (i : σ) : Prop := ∀ (u : σ → L) E (w : {j // j ≠ i} → S) Δ, OrthogonalTripotentDecomposition (k := k) u E → is_valuation_minimal k O u i → siegel_uniformization_1 O (u i) → (∀ j, ReductionCompatible φ (u j.1) (w j)) → OrthogonalTripotentDecomposition (k := k) w Δ →
  ∀ g η A h r, ReductionCompatible φ g (A * ∏ j, h j) → ReductionCompatible φ (u i * η) (A ^ (r + 1) * (∏ j, h j) ^ r * eval_complexity_bound Δ h) → ∃ m, ReductionCompatible φ (u i * m) (A * eval_complexity_bound Δ h) ∧
    ∀ U, DualDerivationBasis k U → ∀ a, ∀ β ≠ (0 : L), EtaleSolution E U a g (U.valuation β) → EtaleSolution E U ((r + 1) * a + 1) η (U.valuation β ^ (r + 1)) → EtaleSolution E U (a + 1) m (U.valuation β)

theorem valuation_comparison_of_relations [CharZero k] [Algebra k Ω] [IsScalarTower k Ω L] (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : etale_solution_closure_laws) (rel : siegel_family_number_field_valuation_condition) (log : polynomial_relation_condition_18) {t : τ → Ω} {y : κ → L} {i : τ}
    {s : {j // j ≠ i} → S} {y' : κ → S} {Δ : κ → Derivation (adjoin k (range s)) S S} (valuation_specialization_of_extension : valuation_coordinate_condition k φ (.inl i : τ ⊕ κ)) (fg : extension_valuation_condition k L)
    (exists_monic_division_degree_bound : is_valuation_minimal k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i)) (exists_injective_matrix_extension : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, ReductionCompatible φ (algebraMap k L c) (algebraMap k S c))
    (hs : ∀ j, ReductionCompatible φ (algebraMap Ω L (t j.1)) (s j)) (hy : ∀ j, ReductionCompatible φ (y j) (y' j)) (f : OrthogonalTripotentDecomposition y D) (f' : OrthogonalTripotentDecomposition y' Δ) {γ : ∀ U : ValuationSubring L, U.ValueGroup}
    (h_ne_zero_397 : ∀ U, γ U ≠ 0) {ι : Type} {x : ι → S} {ρ : S} {w c : ℕ} (h : ∀ b ∈ map_aeval_eq_zero_of_ker_le k x ^ (c + Fintype.card κ + 1), ρ * b ∈ φ '' {g | PairedRepresentationBounds D w γ g.1}) :
    ∀ b ∈ directional_polynomial_function_condition k (Δ ·) x * map_aeval_eq_zero_of_ker_le k x ^ c, ρ * b ∈ φ '' {g | PairedRepresentationBounds D (w + 1) γ g.1} := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k S).injective
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have exists_invariant_of_bounded_degree : ∀ U : ValuationSubring L, DualDerivationBasis Ω U → Over k U := fun U d c => IsScalarTower.algebraMap_apply k Ω L c ▸ d.2 _
  refine hypersurface_bound_of_jacobian _ ⟨⟨⟨φ '' {g | PairedRepresentationBounds D (w + 1) γ g.1}, ?_⟩, 0, fun U _ => ⟨0, fun _ => zero_mem U, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩ ?_ h
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, fun U d => ((finite_bound_of_analytic_condition Ω L f.fg κ y D f U d).2.2 _ _ _ (p U d)).1 _ (q U d), map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    exact ⟨⟨_, (cs a).1⟩ * b, fun U d => semiconj_complexify_pow (q U d) (exists_invariant_of_bounded_degree U d a), by rw [map_mul, (cs a).2, Algebra.smul_def]⟩
  rintro _ ⟨g₁, G₁, rfl⟩ ξ H
  choose g G hg using H
  generalize hz : Sum.elim (algebraMap Ω L ∘ t) y = z at exists_monic_division_degree_bound
  have map_zeta_ratio_inv_action : ∀ j, z (.inl j) = algebraMap Ω L (t j) := fun _ => hz ▸ rfl
  obtain ⟨-, matrix_entry_mem_valuation_ring, ⟨π, un⟩, up, -, derivation_residue_set⟩ := dvd_of_frequently_pow_dvd k L fg _ O z _ exists_monic_division_degree_bound
  obtain ⟨D₀, f₀⟩ := (exists_homogeneous_of_bounded_polynomial k L fg _ z exists_monic_division_degree_bound.1).1.exists
  obtain ⟨E, even_coordinate_form⟩ := (exists_homogeneous_of_bounded_polynomial k L fg _ _ (up π un).1).1.exists
  obtain ⟨complex_block_matrix, exists_alg_equiv_of_fixed_values⟩ := (exists_homogeneous_of_bounded_polynomial k L fg _ z exists_monic_division_degree_bound.1).2 _ E even_coordinate_form
  obtain ⟨v, wed_100⟩ : ∃ v : {j : τ ⊕ κ // j ≠ .inl i} → S, ∀ j, ReductionCompatible φ (z j.1) (v j) := ⟨_, fun j => ⟨matrix_entry_mem_valuation_ring j.1, rfl⟩⟩
  obtain ⟨complexity_functional_splitting, tb⟩ := derivation_residue_set S φ v exists_injective_matrix_extension lo cs wed_100
  obtain ⟨Γ, h_loc_19674⟩ := (exists_homogeneous_of_bounded_polynomial k S complexity_functional_splitting _ v tb).1.exists
  obtain ⟨⟨e, e0, ε⟩, eta_100⟩ := log k L fg _ z D₀ f₀ O _ π E exists_monic_division_degree_bound un even_coordinate_form
  obtain ⟨r1, r2⟩ := rel k Ω L _ κ z D₀ D .inr f₀ (hz ▸ f) (Sum.forall.2 ⟨fun j _ => ⟨_, (map_zeta_ratio_inv_action j).symm⟩, fun a n => (n ⟨a, rfl⟩).elim⟩)
  let n : κ ↪ {j : τ ⊕ κ // j ≠ .inl i} := ⟨fun a => ⟨.inr a, Sum.inr_ne_inl⟩, fun _ _ q => Sum.inr_injective (congrArg Subtype.val q)⟩
  have coeff_add_2 : ∀ P : {j : τ ⊕ κ // j ≠ .inl i} → Prop, (∀ j q, P ⟨.inl j, q⟩) → ∀ j ∉ range n, P j := fun P p =>
    Subtype.forall.2 (Sum.forall.2 ⟨fun j q _ => p j q, fun a _ q => (q ⟨a, rfl⟩).elim⟩)
  have valuation_bound_of_total_degree : v ∘ n = y' := funext fun a => by
    subst hz
    exact (wed_100 (n a)).2.symm.trans (hy a).2
  have add_le_mul_add_div := (rel k _ S _ κ v Γ Δ n h_loc_19674 (valuation_bound_of_total_degree ▸ f') (coeff_add_2 _ fun j q => ⟨⟨_, subset_adjoin k _ ⟨⟨j, fun p => q (congrArg _ p)⟩, rfl⟩⟩, by
    subst hz
    exact (hs _).2.symm.trans (wed_100 ⟨.inl j, q⟩).2⟩)).1
  have differential_lie_comparison_sigma : ReductionCompatible φ (exists_auxiliary_polynomial_degree_bound (D ·) fun o => (g o).1) ((φ g₁ * ∏ a, ξ a) ^ (Fintype.card κ + 1) * eval_complexity_bound Δ ξ) := homogeneous_eval_scale (D := Δ) _ ξ ▸ ReductionCompatible.det
    (Option.forall.2 ⟨fun o => ⟨_, hg o⟩, fun a o => show ReductionCompatible φ (D a (g o).1) (Δ a _) from r1 a (g o).1 ▸ (eta_100 S φ v Γ lo cs wed_100 h_loc_19674 (n a) (g o)).imp fun _ q =>
      q.trans ((add_le_mul_add_div a _).trans (congrArg _ (hg o)))⟩)
  obtain ⟨T, T', b, hT, evr_100, blm_100⟩ : ∃ (T : Ω) (T' : S) (b : _ → S), ReductionCompatible φ (algebraMap Ω L T) T' ∧ ∏ j, b j = T' * ∏ a, ξ a ∧ eval_complexity_bound Γ b = eval_complexity_bound Δ ξ := by
    refine ⟨∏ j : {j : τ ⊕ κ // j ≠ .inl i}, Sum.elim t (fun _ => 1) j.1, _, fun j => Sum.elim (fun _ => v j) (fun _ => (1 : S)) j.1 * Sum.elim (fun _ => (1 : S)) ξ j.1,
      ?_, Finset.prod_mul_distrib.trans (congrArg _
      (Fintype.prod_of_injective n n.2 _ _ (coeff_add_2 _ fun _ _ => rfl) fun _ => rfl).symm), (eval_sum_elim_eq_algebra_map_mul n _ fun a => coeff_add_2 _ fun j q => ?_).trans
        (congrArg _ (Matrix.ext fun a a' => (add_le_mul_add_div a _).trans (congrArg _ (one_mul _))))⟩
    · rw [map_prod]
      exact ReductionCompatible.witt_filtration_finset_prod (Subtype.forall.2 (Sum.forall.2 ⟨fun j q => show ReductionCompatible φ (algebraMap Ω L (t j)) _ from map_zeta_ratio_inv_action j ▸ wed_100 ⟨.inl j, q⟩,
        fun a _ => show ReductionCompatible φ (algebraMap Ω L 1) 1 from (map_one (algebraMap Ω L)).symm ▸ ReductionCompatible.tendsto_of_flat_valuation_transfer⟩))
    · exact (congrArg (Γ a) (mul_one _)).trans (h_loc_19674.dual a _)
  have logarithmic_error_bound_1 : (e : S) ≠ 0 := Nat.cast_ne_zero.2 e0.ne'
  have re := (ReductionCompatible.linear_differential_operator_identity (φ := φ) e).mab_100 ε
  have t0 := exists_monic_division_degree_bound.1.1.ne_zero (.inl i)
  rw [map_zeta_ratio_inv_action] at re t0
  have h_loc_18109 := Function.update_self (β := fun _ => L) (.inl i) π z
  obtain ⟨m, hm, am⟩ := valuation_specialization_of_extension _ E v Γ even_coordinate_form (up π un) (h_loc_18109.symm ▸ un) (fun j => (Function.update_of_ne j.2 π z).symm ▸ wed_100 j) h_loc_19674 (algebraMap Ω L T * (g none).1)
    (eval_complexity_bound E z * algebraMap Ω L ((e : Ω)⁻¹ * T ^ (Fintype.card κ + 1) / t i) * ((exists_auxiliary_polynomial_degree_bound (D ·) fun o => (g o).1) * g₁.1)) (φ g₁) b (Fintype.card κ + 1)
    (by
      convert hT.mul ⟨_, hg none⟩ using 1
      rw [evr_100, Option.elim_none]
      ring) (by
      convert (((ReductionCompatible.linear_differential_operator_identity e).exi_104 logarithmic_error_bound_1).mul re).mul ((hT.pow (Fintype.card κ + 1)).mul (differential_lie_comparison_sigma.mul ⟨g₁.2, rfl⟩)) using 1
      · rw [h_loc_18109, map_div₀, map_mul, map_inv₀, map_natCast, map_pow]
        ring
      · rw [evr_100, blm_100, inv_mul_cancel₀ logarithmic_error_bound_1]
        ring)
  rw [h_loc_18109, blm_100] at hm
  have q : ReductionCompatible φ ((eval_complexity_bound E z)⁻¹ * algebraMap Ω L (e * t i) * m) (φ g₁ * eval_complexity_bound Δ ξ) := by
    convert ((ReductionCompatible.linear_differential_operator_identity e).mul (re.exi_104 logarithmic_error_bound_1)).mul hm using 1
    · rw [map_mul, map_natCast]
      have := un.1
      field_simp
    · rw [mul_inv_cancel₀ logarithmic_error_bound_1, one_mul]
  refine ⟨⟨_, q.1⟩, fun U d => ?_, q.2⟩
  obtain ⟨β, hβ⟩ := U.valuation_surjective (γ U)
  have eventually_eq_of_equal_invariants := (Valuation.ne_zero_iff U.valuation).2 complex_block_matrix
  have l : ∀ a, U.valuation (algebraMap Ω L a) ≤ 1 := fun a => (U.valuation_le_one_iff _).2 (d.2 a)
  have eβ : U.valuation (β / eval_complexity_bound E z ^ w) * U.valuation (eval_complexity_bound E z) ^ w = γ U := by rw [map_div₀, map_pow, hβ, div_mul_cancel₀ _ (pow_ne_zero _ eventually_eq_of_equal_invariants)]
  have A := am U ⟨d.1, exists_invariant_of_bounded_degree U d⟩ w (β / eval_complexity_bound E z ^ w) (div_ne_zero ((Valuation.ne_zero_iff _).1 (hβ.trans_ne (h_ne_zero_397 U))) (pow_ne_zero _ complex_block_matrix))
  rw [homogeneous_relations_change_basis (exists_alg_equiv_of_fixed_values D₀ f₀), homogeneous_relations_change_basis (exists_alg_equiv_of_fixed_values D₀ f₀), homogeneous_relations_change_basis (exists_alg_equiv_of_fixed_values D₀ f₀), r2 U d, r2 U d, r2 U d, pow_succ _ w, pow_succ _ (_ * w), pow_mul', ← mul_assoc (U.valuation _ ^ _), ← mul_assoc (U.valuation _), ← mul_pow, eβ,
    Nat.succ_mul, add_right_comm] at A
  refine scaled_from_cols_weight_le (A (semiconj_complexify_pow (G none U d) (d.2 T)) (scaled_from_cols_weight_le (((finite_bound_of_analytic_condition Ω L f.fg κ y D f U d).2.2 _ _ _ (etale_solution_of_option_family finite_bound_of_analytic_condition f d fun o => G o U d)).2.1 _ _ _ (G₁ U d)) _ ?_)) _ ?_
  · rw [← pow_succ, mul_comm, map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' (l _)) _
  · rw [map_mul, map_inv₀, mul_right_comm, mul_comm (γ U), inv_mul_cancel_left₀ eventually_eq_of_equal_invariants]
    exact mul_le_of_le_one_right' (l _)

end UniformBounds_1.RestrictedValuations.SiegelGeneratorStep
