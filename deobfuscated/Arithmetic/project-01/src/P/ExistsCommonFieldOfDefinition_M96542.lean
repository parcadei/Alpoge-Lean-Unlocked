import P.ExistsUpperTriangularFactor_M33189
import P.TranslatedFrame_M84806

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.operator_matrix_transport_and_adjoint

open ComplexArithmetic.K is_dependent_over_set Module

open private ComplexTorusAction.exists_upper_triangular_factor from P.ExistsUpperTriangularFactor_M33189

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {h_arg_13373 : AddSubgroup (auxiliary_index_type (Fin g))}
  {F F' : V (Fin g) → ℂ}

theorem pow_mem_scaled_lattice {q : ℕ} (h : period_function_condition_1 Ω h_arg_13373 q F) (n : ℕ) : period_function_condition_1 Ω h_arg_13373 (n * q) (F ^ n) := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ => 1, differentiable_const 1, fun x => ?_⟩, fun l _ => funext fun x => ?_⟩
    · simp [AdjointGeneratingTriple.ex_zero_2]
    · simp [trdeg_of_independent_coordinate_polynomials, AdjointGeneratingTriple.ex_zero_2]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

theorem period_function_condition_const_mul {q : ℕ} (h : period_function_condition_1 Ω h_arg_13373 q F) (c : ℂ) :
    period_function_condition_1 Ω h_arg_13373 q fun a => c * F a :=
  (theta_function_space Ω h_arg_13373 q).smul_mem c h

theorem galois_period_compatible_pow {σ : RingAut ℂ} {u : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ h_arg_13373)} (c : galois_period_compatibility σ u F F')
    (n : ℕ) : galois_period_compatibility σ u (F ^ n) (F' ^ n) := fun a =>
  (c a).imp fun _ h => ⟨h.1, fun a' e => by rw [Pi.pow_apply, map_pow, h.2 a' e, Pi.pow_apply]⟩

theorem exists_etale_presentation_of_eigenvector (H : Subgroup (RingAut ℂ)) {L : Type} [Field L] (i : L →+* ℂ)
    (fix : ∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) {ι : Type} (v : ι → ℂ)
    (h : ∀ σ ∈ H, ∃ μ : ℂ, ∀ t, σ (v t) = μ * v t) : ∃ y, is_etale_polynomial_presentation i y v := by
  by_cases z : ∀ t, v t = 0
  · exact ⟨0, 1, one_ne_zero, funext fun t => by simp [z t]⟩
  obtain ⟨t₀, h₀⟩ := not_forall.1 z
  have mem (t : ι) : v t / v t₀ ∈ i.range := fix _ fun σ hσ => by
    obtain ⟨μ, hμ⟩ := h σ hσ
    have μ₀ : μ ≠ 0 := by
      rintro rfl
      exact h₀ ((map_eq_zero σ).1 (by rw [hμ, zero_mul]))
    rw [map_div₀, hμ, hμ, mul_div_mul_left _ _ μ₀]
  choose y hy using mem
  refine ⟨y, v t₀, h₀, funext fun t => ?_⟩
  simp only [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

theorem exi_120 (hΓ : Γ.index ≠ 0) (K : Subgroup Γ) (hK : K.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), ∀ {ι : Type} (v : ι → ℂ),
      (∀ σ ∈ K, ∃ μ : ℂ, ∀ t, σ.1 (v t) = μ * v t) → ∃ y, is_etale_polynomial_presentation i y v := by
  have : (K.map Γ.subtype).FiniteIndex := ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hK hΓ⟩
  obtain ⟨L, hL, hN, -, i, -, fix, -⟩ :=
    exists_field_of_fixed_elements (K.map Γ.subtype).normalCore Subgroup.FiniteIndex.index_ne_zero
  refine ⟨L, hL, hN, i, fun v wed_100 => exists_etale_presentation_of_eigenvector _ i fix v fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hσ)
  exact wed_100 τ hτ

theorem exists_finite_index_stabilizer (X : ComplexTorusAction g k Γ) (b : auxiliary_index_type (Fin g)) :
    ∃ S : Subgroup Γ, S.index ≠ 0 ∧ ∀ σ ∈ S, X.action σ (b : auxiliary_index_type (Fin g) ⧸ X.lattice) = b := by
  obtain ⟨n, n₀, hn⟩ := X.exists_smul_mem_bounded_closure b
  let : MulAction Γ (auxiliary_index_type (Fin g) ⧸ X.lattice) :=
    { smul σ y := X.action σ y
      one_smul y := congr($(map_one X.action) y)
      mul_smul σ τ y := congr($(map_mul X.action σ τ) y) }
  have fin : {y : auxiliary_index_type (Fin g) ⧸ X.lattice | n • y = 0}.Finite :=
    Set.finite_of_encard_le_coe (X.torsion_encard_le n₀)
  have sub : MulAction.orbit Γ (b : auxiliary_index_type (Fin g) ⧸ X.lattice) ⊆ {y | n • y = 0} := by
    rintro _ ⟨σ, rfl⟩
    change n • X.action σ (b : auxiliary_index_type (Fin g) ⧸ X.lattice) = 0
    rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hn, map_zero]
  refine ⟨MulAction.stabilizer Γ (b : auxiliary_index_type (Fin g) ⧸ X.lattice), ?_, fun σ hσ => hσ⟩
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos (fin.subset sub)).2 ⟨_, MulAction.mem_orbit_self _⟩).ne'

theorem exists_common_field_of_definition (X : ComplexTorusAction g k Γ) {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.EvenThetaFamily r F)
    (hG : X.EvenThetaFamily s G) (ne : ∀ a, ∃ l, F l a ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (β : ℂ), (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ a, X.preserves_edge_data a → (∃ x, is_etale_polynomial_presentation i x (F · a)) ∧ (∃ y, is_etale_polynomial_presentation i y (G · a)) ∧
        ∃ w, is_etale_polynomial_presentation i w (Sum.elim (fun l => F l a ^ s ^ 2) fun j => β * G j a ^ r ^ 2) := by
  obtain ⟨HF, h_arg_4265, h_loc_9366⟩ := hF.the_104
  obtain ⟨lie_matrix_subgroup, h_arg_7997, hHG⟩ := hG.the_104
  have rs₀ : r * s ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  have h_loc_10304 (l : ι) : period_function_condition_1 X.Ω X.lattice ((r * s) ^ 2) (F l ^ s ^ 2) := by
    rw [show (r * s) ^ 2 = s ^ 2 * r ^ 2 by ring]
    exact pow_mem_scaled_lattice (hF.form l) _
  have prime_weighted_sum (j : κ) : period_function_condition_1 X.Ω X.lattice ((r * s) ^ 2) (G j ^ r ^ 2) := by
    rw [show (r * s) ^ 2 = r ^ 2 * s ^ 2 by ring]
    exact pow_mem_scaled_lattice (hG.form j) _
  have smul_pow (d : ℂ) (n : ℕ) (H : V (Fin g) → ℂ) : (d • H) ^ n = d ^ n • H ^ n :=
    funext fun x => by simp [mul_pow]
  obtain ⟨β, K, hK, hβ, key⟩ : ∃ (β : ℂ) (K : Subgroup Γ), K.index ≠ 0 ∧ (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ σ ∈ K, ∃ d d' : ℂ, (∀ l, galois_period_compatibility σ.1 (X.action σ) (F l) (d • F l)) ∧
        (∀ j, galois_period_compatibility σ.1 (X.action σ) (G j) (d' • G j)) ∧ σ.1 β * d' ^ r ^ 2 = β * d ^ s ^ 2 := by
    by_cases hz : ∀ j a, G j a = 0
    · refine ⟨0, HF ⊓ lie_matrix_subgroup, Subgroup.index_inf_ne_zero h_arg_4265 h_arg_7997, Or.inr hz, fun σ hσ => ?_⟩
      obtain ⟨d, -, hd⟩ := h_loc_9366 σ hσ.1
      obtain ⟨d', -, hd'⟩ := hHG σ hσ.2
      exact ⟨d, d', hd, hd', by simp⟩
    push Not at hz
    obtain ⟨j₀, a₀, h₀⟩ := hz
    obtain ⟨b, hb⟩ : ∃ b, G j₀ (chain_of_injective_reindexing b) ≠ 0 := by
      by_contra hb
      push Not at hb
      exact h₀ (congrFun (eq_zero_of_vanishes_on_chain X.exi_130 (hG.form j₀).1 hb) a₀)
    obtain ⟨l₁, hl₁⟩ := ne (chain_of_injective_reindexing b)
    obtain ⟨S, S₀, hS⟩ := exists_finite_index_stabilizer X b
    refine ⟨F l₁ (chain_of_injective_reindexing b) ^ s ^ 2 / G j₀ (chain_of_injective_reindexing b) ^ r ^ 2, HF ⊓ lie_matrix_subgroup ⊓ S,
      Subgroup.index_inf_ne_zero (Subgroup.index_inf_ne_zero h_arg_4265 h_arg_7997) S₀,
      Or.inl (div_ne_zero (pow_ne_zero _ hl₁) (pow_ne_zero _ hb)), fun σ hσ => ?_⟩
    obtain ⟨d, d₀, hd⟩ := h_loc_9366 σ hσ.1.1
    obtain ⟨d', h_loc_7605, hd'⟩ := hHG σ hσ.1.2
    obtain ⟨c, c₀, hc⟩ := ComplexTorusAction.exists_upper_triangular_factor ((r * s) ^ 2) (hS σ hσ.2)
    have upper_half_plane_twist := hc _ _ ((theta_function_space _ _ _).smul_mem (d ^ s ^ 2) (h_loc_10304 l₁))
      (smul_pow d _ (F l₁) ▸ galois_period_compatible_pow (hd l₁) (s ^ 2))
    have h_loc_16674 := hc _ _ ((theta_function_space _ _ _).smul_mem (d' ^ r ^ 2) (prime_weighted_sum j₀))
      (smul_pow d' _ (G j₀) ▸ galois_period_compatible_pow (hd' j₀) (r ^ 2))
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, map_pow] at upper_half_plane_twist h_loc_16674
    refine ⟨d, d', hd, hd', ?_⟩
    rw [map_div₀, map_pow, map_pow, upper_half_plane_twist, h_loc_16674]
    field_simp
  obtain ⟨L, hL, hN, i, hi⟩ := exi_120 hΓ K hK
  refine ⟨L, hL, hN, i, β, hβ, fun a ha => ⟨hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_⟩⟩
  · obtain ⟨d, -, hd, -, -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ r hF.ne_zero hF.even
    refine ⟨κ * d, fun l => ?_⟩
    rw [hκ _ _ (hF.form l) ((theta_function_space _ _ _).smul_mem d (hF.form l)) (hd l)]
    simp [mul_assoc]
  · obtain ⟨-, d', -, hd', -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ s hG.ne_zero hG.even
    refine ⟨κ * d', fun j => ?_⟩
    rw [hκ _ _ (hG.form j) ((theta_function_space _ _ _).smul_mem d' (hG.form j)) (hd' j)]
    simp [mul_assoc]
  · obtain ⟨d, d', hd, hd', eβ⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ (r * s) rs₀ (hF.even.mul_right s)
    refine ⟨κ * d ^ s ^ 2, ?_⟩
    rintro (l | j)
    · have e := hκ _ _ (h_loc_10304 l) ((theta_function_space _ _ _).smul_mem (d ^ s ^ 2) (h_loc_10304 l))
        (smul_pow d _ (F l) ▸ galois_period_compatible_pow (hd l) (s ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inl, e]
      ring
    · have e := hκ _ _ (prime_weighted_sum j) ((theta_function_space _ _ _).smul_mem (d' ^ r ^ 2) (prime_weighted_sum j))
        (smul_pow d' _ (G j) ▸ galois_period_compatible_pow (hd' j) (r ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inr, map_mul, e]
      linear_combination (κ * G j a ^ r ^ 2) * eβ

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.operator_matrix_transport_and_adjoint
