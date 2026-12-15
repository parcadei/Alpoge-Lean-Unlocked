import P.WeightedIrreducibilityBounds_M71291
import P.LocalizationRelationOfWeightedSumEqZer_M00373

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

theorem derivation_of_leibniz_1 {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module B M] (f : A →+* B) (a : B)
    (h : ((algebraMap B (Localization.Away a)).comp f).FormallyUnramified) (δ : B →+ M)
    (l : ∀ x y, δ (x * y) = x • δ y + y • δ x) (z : ∀ x, δ (f x) = 0) (b : B) : ∃ N : ℕ, a ^ N • δ b = 0 := by
  let := f.toAlgebra
  let := Module.compHom M f
  have : IsScalarTower A B M := ⟨fun x y m => mul_smul (f x) y m⟩
  have : Algebra.FormallyUnramified A (Localization.Away a) := RingHom.formallyUnramified_algebraMap.1 (by
    rw [IsScalarTower.algebraMap_eq A B]; exact h)
  let D : Derivation A B M := .mk' { δ with map_smul' := fun x y => (l (f x) y).trans (by rw [z, smul_zero, add_zero]; rfl) } l
  obtain ⟨⟨_, N, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a)
    (KaehlerDifferential.map A A B (Localization.Away a))).1 (Subsingleton.elim
      (KaehlerDifferential.map A A B (Localization.Away a) (KaehlerDifferential.D A B b)) 0)
  have := congrArg D.liftKaehlerDifferential (show a ^ N • KaehlerDifferential.D A B b = 0 from e)
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at this
  exact ⟨N, this⟩

theorem derivation_zero_of_etale {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] {S S' : Subring B} (le : S ≤ S') (a : S)
    (h : (Localization.awayMap (Subring.inclusion le) a).Etale) (δ : B →+ M) (l : ∀ x y, δ (x * y) = x • δ y + y • δ x)
    (z : ∀ ⦃x⦄, x ∈ S → δ x = 0) {b : B} (hb : b ∈ S') : ∃ N : ℕ, a.1 ^ N • δ b = 0 :=
  derivation_of_leibniz_1 (Subring.inclusion le) (Subring.inclusion le a) (by
    have := RingHom.FormallyUnramified.stableUnderComposition (algebraMap S _) _
      (RingHom.formallyUnramified_algebraMap.2 inferInstance) h.formallyUnramified
    rwa [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp] at this)
    (δ.comp S'.subtype.toAddMonoidHom) (fun a b => l a b) (fun a => z a.2) ⟨b, hb⟩

def exists_alg_closed_constants {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (δ : B →+ M) (l : ∀ x y, δ (x * y) = x • δ y + y • δ x) :
    Subring B := { δ.ker with
  mul_mem' := fun {a b} (x : δ a = 0) (y : δ b = 0) => show δ _ = 0 by rw [l, x, y, smul_zero, smul_zero, add_zero]
  one_mem' := by simpa using l 1 1 }

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : FiniteRelationWitnesses m}
theorem algebraic_number_map_eq_constant {σ : Type} (a : Alg_100) : algebraMap Alg_100 (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem relation_mem_top_algebra (G : PairedRepresentationBounds m V p) (I : FiniteRelationWitnesses m) : m.J I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ => m.subspace_le_top_image (h.2.gen.1 I)
theorem transfer_derivation_mem (G : PairedRepresentationBounds m V p) (c : m.κ →₀ ℕ) (I : FiniteRelationWitnesses m) : transfer_derivation_bounds m c I ∈ m.A V ⊤ :=
  mul_mem (m.mem_submonoid_of_conjugate_period_lattice V c) (mul_mem (m.coordinate_mem_of_irreducible_chart V _) (relation_mem_top_algebra G I))

theorem relation_term_value : threshold_subspace_1 := by
  intro T m V p G c hc I M _
  have hm := transfer_derivation_mem G c I
  obtain ⟨-, K, π, s, -, g⟩ := G
  refine (and_iff_right_of_imp fun H => ?_).2 fun δ l z f h e => derivation_of_leibniz_1 _ h (g.exists_unique_adic_variable_lift ⊤ le_top c hc I h (m.truncated_cubic_coefficient_le V)
    (fun b => ⟨_, m.coordinate_mem_of_irreducible_chart V (I b)⟩) e fun _ => rfl).formallyUnramified δ l (fun P => ?_) f
  · intro _ δ l map_zeta_ratio_inv_action determinant_product_equations_of_fintype f
    choose N hN using fun i => @H (Module.compHom M (m.A V ⊤).subtype) (δ.comp (m.A V ⊤).subtype.toAddMonoidHom) (fun a b => l a b) (by
      rintro ⟨_, _⟩ (⟨a, -, rfl⟩ | ⟨b, rfl⟩)
      exacts [map_zeta_ratio_inv_action a, determinant_product_equations_of_fintype b]) ⟨_, m.coordinate_mem_of_irreducible_chart V i⟩ ⟨_, hm⟩ rfl
    let δ' := (DistribSMul.toAddMonoidHom M (transfer_derivation_bounds m c I ^ ∑ i, N i)).comp δ
    have l' : ∀ x y, δ' (x * y) = x • δ' y + y • δ' x := fun x y => by simp [δ', l, smul_comm x, smul_comm y]
    have k : m.A ⊤ ⊤ ≤ exists_alg_closed_constants δ' l' := m.generated_subring_le (fun a _ => show transfer_derivation_bounds m c I ^ (∑ i, N i) • δ (algebraMap Alg_100 T.R a) = 0 by
      rw [map_zeta_ratio_inv_action, smul_zero]) fun i => by
      obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      change transfer_derivation_bounds m c I ^ (∑ i, N i) • δ (m.z i) = 0
      rw [e, pow_add, mul_smul, show transfer_derivation_bounds m c I ^ N i • δ (m.z i) = 0 from hN i, smul_zero]
    obtain ⟨A, a1, a2⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun _ : Unit => f
    obtain ⟨le, exists_unique_adic_variable_lift⟩ := a1.double_pair_ring_condition
    obtain ⟨n, e⟩ := derivation_zero_of_etale le ⟨_, m.mem_submonoid_of_conjugate_period_lattice ⊤ c⟩ (exists_unique_adic_variable_lift c hc _ rfl).1 δ' l' k (PadicComplexRealization.mem_top_algebra (a2 ()))
    refine ⟨n + ∑ i, N i, ?_⟩
    rw [pow_add, mul_smul, show transfer_derivation_bounds m c I ^ n = (m.z (I 0) * m.J I) ^ n * m.compare_compatible_matrix_images c ^ n by rw [transfer_derivation_bounds, mul_pow, mul_comm], mul_smul]
    exact smul_eq_zero_of_right _ e
  · change _ ∈ exists_alg_closed_constants δ l
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C]; exact z _ (.inl a.2)
    | add P Q a b => rw [map_add]; exact add_mem a b
    | mul_X P i a => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact mul_mem a (z _ (.inr ⟨i, rfl⟩))

theorem coeff_mul_sub_extremes_mem {σ S : Type} [CommRing S] (W : AddSubgroup S) (F G : MvPowerSeries σ S) {a : σ →₀ ℕ} (a0 : a ≠ 0)
    (h : ∀ b < a, ∀ c < a, coeff b F * coeff c G ∈ W) :
    coeff a (F * G) - constantCoeff F * coeff a G - constantCoeff G * coeff a F ∈ W := by
  classical
  rw [coeff_mul, ← Finset.sum_sdiff (s₁ := {(0, a), (a, 0)}) (by simp [Finset.insert_subset_iff]), Finset.sum_pair (by simp [a0]),
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, mul_comm (coeff a F), sub_sub, add_sub_cancel_right]
  refine sum_mem fun ⟨b, c⟩ e => ?_
  simp only [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at e
  obtain ⟨rfl, e1, e2⟩ := e
  exact h b (lt_add_of_pos_right b (pos_iff_ne_zero.2 fun z => e2 (by simp [z]))) c
    (lt_add_of_pos_left c (pos_iff_ne_zero.2 fun z => e1 (by simp [z])))

theorem power_series_lift_comparison (G : PairedRepresentationBounds m V p) (hc : c ∈ m.χ) {x : T.X} (h : T.ev x (transfer_derivation_bounds m c I) ≠ 0) {σ : Type}
    (τ τ' : T.R →ₐ[Alg_100] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f) (a' : ∀ f, constantCoeff (τ' f) = T.ev x f)
    (e : ∀ b, τ (m.z (I b)) = τ' (m.z (I b))) (f : T.R) : τ f = τ' f := by
  let := Module.compHom ℂ (T.ev x : T.R →+* ℂ)
  suffices ∀ μ f, coeff μ (τ f - τ' f) = 0 from sub_eq_zero.1 (MvPowerSeries.ext fun μ => this μ f)
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    have z : ∀ f, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, a', sub_self]
    obtain rfl | mu_ne_zero := eq_or_ne μ 0
    · exact z
    intro f
    obtain ⟨N, q⟩ := (relation_term_value T m V p G c hc I ℂ).1 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
      rw [map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
        have evr_100 := coeff_mul_sub_extremes_mem ⊥ (τ f) (τ g - τ' g) mu_ne_zero fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
        have blm_100 := coeff_mul_sub_extremes_mem ⊥ (τ' g) (τ f - τ' f) mu_ne_zero fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
        rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at evr_100 blm_100
        change coeff μ (τ (f * g) - τ' (f * g)) = T.ev x f * coeff μ (τ g - τ' g) + T.ev x g * coeff μ (τ f - τ' f)
        rw [← a, ← a', ← evr_100, ← blm_100, ← map_add, map_mul, map_mul]
        exact congrArg _ (by ring)) (fun b => by simp) (fun b => by simp [e]) f
    exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)

theorem fg_adjoin_and_is_transcendence_basis : parabolic_automorphism_condition := by
  intro T m V p G c hc x I τ h t r σ a f
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by simp [a]
  have s := hasSubst_of_constantCoeff_zero z
  have k : ∀ y : ℂ, substAlgHom s (C y) = C y := (substAlgHom s).commutes
  rw [← coe_substAlgHom s]
  refine power_series_lift_comparison G hc h σ (((substAlgHom s).restrictScalars Alg_100).comp τ) a (fun f => ?_) (fun b => ?_) f
  · change constantCoeff (substAlgHom s (τ f)) = _
    rw [← sub_add_cancel (τ f) (C (T.ev x f)), map_add, map_add, k, coe_substAlgHom,
      constantCoeff_subst_eq_zero s z (by simp [t.1]), zero_add, constantCoeff_C]
  · change _ = substAlgHom s (τ _)
    rw [t.2, map_add, k, substAlgHom_X, add_sub_cancel]

end finite_scale_index.IntegralValuations.P
