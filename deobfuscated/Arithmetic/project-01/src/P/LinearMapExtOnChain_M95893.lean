import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.AuxiliaryPolynomialBoundsPow_M60051
import P.IntegralConditionOfDvd_M51775

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

namespace torus_hom_lifting

noncomputable def real_coordinate_basis_1 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (V (Fin n)) :=
  (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))

noncomputable def rational_coordinate_basis_1 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℚ (auxiliary_index_type (Fin n)) :=
  (Pi.basisFun ℚ (Fin n)).prod (Pi.basisFun ℚ (Fin n))

theorem reindex_modular_index {n : ℕ} (i : Fin n ⊕ Fin n) : chain_of_injective_reindexing (rational_coordinate_basis_1 n i) = real_coordinate_basis_1 n i := by
  rcases i with i | i <;> ext j <;> simp [rational_coordinate_basis_1, real_coordinate_basis_1, chain_of_injective_reindexing, Pi.single_apply] <;> split_ifs <;> simp

theorem linear_map_ext_on_chain {n : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M] {F G : V (Fin n) →ₗ[ℝ] M}
    (h : ∀ a, F (chain_of_injective_reindexing a) = G (chain_of_injective_reindexing a)) : F = G :=
  (real_coordinate_basis_1 n).ext fun i => by rw [← reindex_modular_index, h]

noncomputable def real_extend_linear_map {n m : ℕ} (f : auxiliary_index_type (Fin n) →ₗ[ℚ] auxiliary_index_type (Fin m)) : V (Fin n) →ₗ[ℝ] V (Fin m) :=
  (real_coordinate_basis_1 n).constr ℝ fun i => chain_of_injective_reindexing (f (rational_coordinate_basis_1 n i))

theorem chain_map_single {n m : ℕ} (f : auxiliary_index_type (Fin n) →ₗ[ℚ] auxiliary_index_type (Fin m)) (a : auxiliary_index_type (Fin n)) : real_extend_linear_map f (chain_of_injective_reindexing a) = chain_of_injective_reindexing (f a) := by
  have : (real_extend_linear_map f).restrictScalars ℚ ∘ₗ matrix_to_period = matrix_to_period ∘ₗ f :=
    (rational_coordinate_basis_1 n).ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      change real_extend_linear_map f (chain_of_injective_reindexing _) = chain_of_injective_reindexing _
      rw [reindex_modular_index, real_extend_linear_map, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this a

noncomputable def period_real_linear_map_1 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ) : V (Fin n) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := eve_101 Ω
  map_add' a b := by
    ext i
    simp [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Pi.add_apply, RingHom.id_apply, Complex.real_smul]
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

noncomputable def invariant_form_coordinates_1 (n : ℕ) : V (Fin n) →ₗ[ℝ] V (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym
    (fun a b c => by simp [sym, add_dotProduct]; ring)
    (fun t a b => by simp [sym, smul_dotProduct]; ring)
    (fun a b c => by simp [sym, dotProduct_add]; ring)
    (fun t a b => by simp [sym, dotProduct_smul]; ring)

def complex_matrix_real_linear_map {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun := (M *ᵥ ·)
  map_add' := mulVec_add M
  map_smul' t x := by simpa using mulVec_smul M (t : ℂ) x

end torus_hom_lifting

open torus_hom_lifting in
theorem finite_matrix_family_property_3 : torus_hom_lifting := by
  intro g k Γ X c p q c₀ hp hq
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ NondegenerateAdjointRepresentation (Fin g)) : (c * k) • p l ∈ NondegenerateAdjointRepresentation _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    proper_idempotent_condition X.exi_130 hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : auxiliary_index_type (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := exists_descended_action X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.der_100 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.torus_approximation_of_linear_maps hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  have exponent : ∀ l ∈ NondegenerateAdjointRepresentation (Fin h), (k * k * c) • l ∈ L := fun l hl => by
    change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (mem_of_integral_substitutions fun m hm => (exists_integer_substitution (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, auxiliary_substitution_nsmul_left, hp.adjoint, keep, substitution_smul_right]
  let Y : ComplexTorusAction h (k * k * c) Γ := ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀,
    fun a ha => int a (X.le ha), exponent, fun σ => (law σ).1, fun σ => (law σ).2⟩
  have scale_eq_period_matrix_mul_vec : period_real_linear_map_1 X.Ω ∘ₗ real_extend_linear_map φ = complex_matrix_real_linear_map M ∘ₗ period_real_linear_map_1 W := linear_map_ext_on_chain fun b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, chain_map_single]
    exact linear b
  let χ : Hom Y X :=
    { exists_bounded_rational_representation := φ
      real := real_extend_linear_map φ
      real_reindex := chain_map_single φ
      linear := ⟨M, fun a => LinearMap.congr_fun scale_eq_period_matrix_mul_vec a⟩
      lattice := fun _ ha => ha
      action := fun σ a a' e => by
        rw [← hι, ← hι, ← hu]
        exact congrArg ι e }
  have iso : (invariant_form_coordinates_1 g).compl₁₂ (real_extend_linear_map φ) (real_extend_linear_map φ) = invariant_form_coordinates_1 h := linear_map_ext_on_chain fun a => linear_map_ext_on_chain fun b => by
    rw [LinearMap.compl₁₂_apply, chain_map_single, chain_map_single]
    simp only [invariant_form_coordinates_1, LinearMap.mk₂_apply]
    rw [sym_reindex_eq_substitution, sym_reindex_eq_substitution, isometry]
  have cover : real_extend_linear_map φ ∘ₗ real_extend_linear_map ψ = q := linear_map_ext_on_chain fun a => by
    simp only [LinearMap.comp_apply, chain_map_single]
    rw [range, hq]
  exact ⟨h, lt, Y, χ, ⟨fun a b => DFunLike.congr_fun (DFunLike.congr_fun iso a) b, fun _ ha => ha⟩,
    fun x => ⟨real_extend_linear_map ψ x, LinearMap.congr_fun cover x⟩⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
