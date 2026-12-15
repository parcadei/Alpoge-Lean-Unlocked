module
public import P.MapCoefficientsOfAlgebraCompatibility_M77838
import P.CompactChartDensityGluing_M21712
import P.PowUnit_M38715

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 com_125.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]

theorem PrimeIdealRankExtension.base_preserving_action_on_lattice {B : PrimeIdealModel 𝔽 O M P 𝔓} (l : PrimeIdealRankExtension B) (a : B.T.AdmissibleSubobjectAction Γ)
    (pri_108 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.frobenius_descent_of_stable t S) = B.frobenius_descent_of_stable t (a.app g S)) :
    ∃ theta_conjugation_inverse_matrix : Fin_101.AdmissibleSubobjectAction Γ l.N, ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above ((theta_conjugation_inverse_matrix.hom g).app κ X) = a.app g (l.above X) := by
  have hC : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above X ∈ B.T.C κ :=
    fun X => ((l.range _).1 ⟨X, rfl⟩).1
  have hei_109 : ∀ (g : Γ) {κ : Type} [Fintype κ],
      a.app g (PrimeModularArithmetic_1.low B.T κ) = PrimeModularArithmetic_1.low B.T κ := by
    intro g κ _
    exact a.scaled_power_eq_sup g 1
  have hR : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), ∃ Y, l.above Y = a.app g (l.above X) := by
    intro g κ _ X
    obtain ⟨hX, hlo, hhi⟩ := (l.range (l.above X)).1 ⟨X, rfl⟩
    refine (l.range _).2 ⟨a.mem g _ hX, ?_, ?_⟩
    · have h := (a.valuation_le_iff_inv_mul_mem_comap g PrimeModularArithmetic_1.lie_commutator_criterion hX).2 hlo
      rwa [hei_109] at h
    · have h := (a.valuation_le_iff_inv_mul_mem_comap g hX Closed_1.origin_mem_unit_cone_1).2 hhi
      rwa [a.o g κ] at h
  have hspec : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above (hR g X).choose = a.app g (l.above X) := by
    intro g κ _ X
    exact (hR g X).choose_spec
  have hinv : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g⁻¹ (hR g X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.inv_mul_vec_mul_vec_and_converse g (hC X)]
  have hinv' : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g (hR g⁻¹ X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.action_inv_cancel g (hC X)]
  let φ : Γ → ∀ (κ : Type) [Fintype κ], l.N.Sub κ ≃o l.N.Sub κ := fun g κ _ =>
    { toFun := fun X => (hR g X).choose
      invFun := fun X => (hR g⁻¹ X).choose
      left_inv := fun X => hinv g X
      right_inv := fun X => hinv' g X
      map_rel_iff' := by
        intro X Y
        change (hR g X).choose ≤ (hR g Y).choose ↔ X ≤ Y
        rw [← l.above.le_iff_le, hspec, hspec, a.valuation_le_iff_inv_mul_mem_comap g (hC X) (hC Y), l.above.le_iff_le] }
  have hφ : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above (φ g κ X) = a.app g (l.above X) := by
    intro g κ _ X
    exact hspec g X
  have h_loc_19729 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (Y : B.T.Sub κ)
      (S' : B.T.Sub κ'), Y ≤ B.eventually_distance_bound_of_rationality t S' ↔ B.frobenius_descent_of_stable t Y ≤ S' := by
    intro κ κ' _ _ t Y S'
    have h1 : Y ≤ B.eventually_distance_bound_of_rationality t S' ↔ (B.iso κ).symm Y ≤ ((B.iso κ').symm S').exi_108 t :=
      (B.iso κ).symm.le_symm_apply
    have h2 : B.frobenius_descent_of_stable t Y ≤ S' ↔ ((B.iso κ).symm Y).map t ≤ (B.iso κ').symm S' :=
      (B.iso κ').le_symm_apply.symm
    rw [h1, h2]
    exact Submodule.map_le_iff_le_comap.symm
  have h_ne_zero_1173 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → B.eventually_distance_bound_of_rationality t S' ⊓ B.T.o.pow κ ∈ B.T.C κ := by
    intro κ κ' _ _ t S' hS'
    rw [inf_comm]
    exact B.matrix_compatibility_2 t _ Closed_1.origin_mem_unit_cone_1 S' hS'
  have hlo_102 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.eventually_distance_bound_of_rationality t S' ⊓ B.T.o.pow κ) ≤ B.eventually_distance_bound_of_rationality t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    have hU := h_ne_zero_1173 t S' hS'
    refine le_inf ?_ ?_
    · rw [h_loc_19729, ← pri_108 g t _ hU, a.valuation_le_iff_inv_mul_mem_comap g (show B.frobenius_descent_of_stable t _ ∈ B.T.C κ' from B.matrix_class_compat t _ hU) hS', ← h_loc_19729]
      exact inf_le_left
    · have h := (a.valuation_le_iff_inv_mul_mem_comap g hU Closed_1.origin_mem_unit_cone_1).2 inf_le_right
      rwa [a.o g κ] at h
  have hcop : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.eventually_distance_bound_of_rationality t S' ⊓ B.T.o.pow κ) = B.eventually_distance_bound_of_rationality t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    refine le_antisymm (hlo_102 g t S' hS') ?_
    have hS'' := a.mem g S' hS'
    have hV := h_ne_zero_1173 t _ hS''
    have h1 := hlo_102 g⁻¹ t _ hS''
    rw [a.inv_mul_vec_mul_vec_and_converse g hS'] at h1
    rw [← a.action_inv_cancel g hV]
    exact (a.valuation_le_iff_inv_mul_mem_comap g (a.mem g⁻¹ _ hV) (h_ne_zero_1173 t S' hS')).2 h1
  let hom : Γ → l.N.toint_102.Hom l.N.toint_102 := fun g =>
    { app := fun κ _ =>
        { toFun := φ g κ
          map_sup' := fun X Y => SupHomClass.map_sup (φ g κ) X Y
          map_inf' := fun X Y => InfHomClass.map_inf (φ g κ) X Y
          map_top' := TopHomClass.map_top (φ g κ)
          map_bot' := BotHomClass.map_bot (φ g κ) }
      map_polynomial_action := by
        intro κ κ' _ _ t X
        change φ g κ' (X.map t) = (φ g κ X).map t
        apply l.above.injective
        rw [hφ, l.map, l.map, hφ, a.sup g _ (show B.frobenius_descent_of_stable t (l.above X) ∈ B.T.C κ' from B.matrix_class_compat t _ (hC X)) _ PrimeModularArithmetic_1.lie_commutator_criterion, pri_108 g t _ (hC X),
          hei_109]
      matrix_identity_2 := by
        intro κ κ' _ _ t X
        change φ g κ (X.exi_108 t) = (φ g κ' X).exi_108 t
        apply l.above.injective
        rw [hφ, l.comap, l.comap, hφ, hcop g t _ (hC X)] }
  refine ⟨{ hom := hom, one := ?_, mul := ?_, eta_100 := ?_ }, ?_⟩
  · intro κ _ X
    change φ 1 κ X = X
    apply l.above.injective
    rw [hφ, a.one _ (hC X)]
  · intro g g' κ _ X
    change φ (g * g') κ X = φ g κ (φ g' κ X)
    apply l.above.injective
    rw [hφ, hφ, hφ, a.mul g g' _ (hC X)]
  · intro g κ _ X
    change Fin_101.eta_100 (φ g κ X) = Fin_101.eta_100 X
    rw [l.eta_100, l.eta_100, hφ]
    have h := a.rel g _ (hC X) _ (PrimeModularArithmetic_1.lie_commutator_criterion (T := B.T) (ι := κ))
    rw [hei_109] at h
    exact congrArg ENNReal.toReal h
  · intro g κ _ X
    exact hφ g X

theorem exists_equivariant_subspace_map_1 {N : Fin_101.{0} O} {N' : Fin_101.{0} (O ⧸ 𝔓)} (e : Fin_101.Sub_100 N N')
    (theta_conjugation_inverse_matrix : Fin_101.AdmissibleSubobjectAction Γ N) :
    ∃ h_arg_629 : Fin_101.AdmissibleSubobjectAction Γ N', ∀ (g : Γ) {κ : Type} [Fintype κ] (X : N.Sub κ),
      e.app κ ((theta_conjugation_inverse_matrix.hom g).app κ X) = (h_arg_629.hom g).app κ (e.app κ X) := by
  have hlift : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (O ⧸ 𝔓)),
      ∃ t₀ : Matrix κ ι O, t₀.map (algebraMap O (O ⧸ 𝔓)) = t := by
    intro ι κ _ _ t
    refine ⟨fun i j => (Ideal.Quotient.mk_surjective (t i j)).choose, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Ideal.Quotient.algebraMap_eq]
    exact (Ideal.Quotient.mk_surjective (t i j)).choose_spec
  have eval2_smul_of_is_homogeneous : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (A : N'.Sub ι),
      (e.app κ).symm (A.map (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app ι).symm A).map t₀ := by
    intro ι κ _ _ t₀ A
    rw [OrderIso.symm_apply_eq, e.map_polynomial_action, OrderIso.apply_symm_apply]
  have aev_102 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (B : N'.Sub κ),
      (e.app ι).symm (B.exi_108 (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app κ).symm B).exi_108 t₀ := by
    intro ι κ _ _ t₀ B
    rw [OrderIso.symm_apply_eq, e.matrix_identity_2, OrderIso.apply_symm_apply]
  let h : Γ → N'.toint_102.Hom N'.toint_102 := fun g =>
    { app := fun ι _ =>
        { toFun := fun A => e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm A))
          map_sup' := fun A B => by
            change e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm (A ⊔ B))) = _
            rw [SupHomClass.map_sup, SupHomClass.map_sup, SupHomClass.map_sup]
          map_inf' := fun A B => by
            change e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm (A ⊓ B))) = _
            rw [InfHomClass.map_inf, InfHomClass.map_inf, InfHomClass.map_inf]
          map_top' := by
            change e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm ⊤)) = ⊤
            rw [TopHomClass.map_top, TopHomClass.map_top, TopHomClass.map_top]
          map_bot' := by
            change e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm ⊥)) = ⊥
            rw [BotHomClass.map_bot, BotHomClass.map_bot, BotHomClass.map_bot] }
      map_polynomial_action := by
        intro ι κ _ _ t A
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app κ ((theta_conjugation_inverse_matrix.hom g).app κ ((e.app κ).symm (A.map _))) =
          (e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm A))).map _
        rw [eval2_smul_of_is_homogeneous, (theta_conjugation_inverse_matrix.hom g).map_polynomial_action, e.map_polynomial_action]
      matrix_identity_2 := by
        intro ι κ _ _ t B
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm (B.exi_108 _))) =
          (e.app κ ((theta_conjugation_inverse_matrix.hom g).app κ ((e.app κ).symm B))).exi_108 _
        rw [aev_102, (theta_conjugation_inverse_matrix.hom g).matrix_identity_2, e.matrix_identity_2] }
  refine ⟨{ hom := h, one := ?_, mul := ?_, eta_100 := ?_ }, ?_⟩
  · intro ι _ A
    show e.app ι ((theta_conjugation_inverse_matrix.hom 1).app ι ((e.app ι).symm A)) = A
    rw [theta_conjugation_inverse_matrix.one, OrderIso.apply_symm_apply]
  · intro g g' ι _ A
    show e.app ι ((theta_conjugation_inverse_matrix.hom (g * g')).app ι ((e.app ι).symm A)) =
      e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm (e.app ι ((theta_conjugation_inverse_matrix.hom g').app ι ((e.app ι).symm A)))))
    rw [theta_conjugation_inverse_matrix.mul, OrderIso.symm_apply_apply]
  · intro g ι _ A
    show Fin_101.eta_100 (e.app ι ((theta_conjugation_inverse_matrix.hom g).app ι ((e.app ι).symm A))) = Fin_101.eta_100 A
    rw [e.app_preserves_bound, theta_conjugation_inverse_matrix.eta_100, ← e.app_preserves_bound, OrderIso.apply_symm_apply]
  · intro g κ _ X
    show _ = e.app κ ((theta_conjugation_inverse_matrix.hom g).app κ ((e.app κ).symm (e.app κ X)))
    rw [OrderIso.symm_apply_apply]

end ExtendedRiemannHypothesis_1.Sub_100
