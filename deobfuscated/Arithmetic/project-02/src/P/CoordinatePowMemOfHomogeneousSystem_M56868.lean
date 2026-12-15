import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical Matrix

namespace weighted_integral_identity

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem valuation_subring_smul {V : ValuationSubring K} (c : V) (w : W) : c • w = (c : K) • w := rfl

theorem map_mem_span_range_3 {V : ValuationSubring K} (f : W →ₗ[K] W') {S : Set W} {T : Set W'}
    (h : ∀ y ∈ S, f y ∈ Submodule.span V T) {y : W} (hy : y ∈ Submodule.span V S) :
    f y ∈ Submodule.span V T := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [valuation_subring_smul, map_smul]; exact smul_mem_integral_differential_span c.2 hy

theorem span_scaled_differentials_le {V : ValuationSubring K} {α : Type} (d : α → W) {S S' : Set α} (hS : S ⊆ S')
    {a a' : K} (ha' : a' ≠ 0) (h : a / a' ∈ V) :
    Submodule.span V ((fun f => a • d f) '' S) ≤ Submodule.span V ((fun f => a' • d f) '' S') := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have e : a • d f = (a / a') • (a' • d f) := by rw [smul_smul, div_mul_cancel₀ _ ha']
  show a • d f ∈ _
  rw [e]
  exact smul_mem_integral_differential_span h (Submodule.subset_span ⟨f, hS hf, rfl⟩)


section Maps

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r n : ℕ}

theorem up_smul (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

theorem up_sum_smul {α : Type} (A : Finset α) (c : α → Ω) (q : α → Fin r → Ω) :
    up K (∑ i ∈ A, c i • q i) = ∑ i ∈ A, algebraMap Ω K (c i) • up K (q i) := by
  ext j
  · simp [up, Finset.sum_apply, Prod.fst_sum, map_sum, Algebra.smul_def]
  · simp [up, Prod.snd_sum]

def germ_linear_substitution (π : Matrix (Fin n) (Fin r) Ω) : GermExpressionBound K r →ₗ[K] GermExpressionBound K n where
  toFun g := (π.map (algebraMap Ω K) *ᵥ g.1, g.2)
  map_add' g g' := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c g := by ext <;> simp [Matrix.mulVec_smul]

theorem germ_linear_substitution_apply (π : Matrix (Fin n) (Fin r) Ω) (g : GermExpressionBound K r) :
    germ_linear_substitution π g = (π.map (algebraMap Ω K) *ᵥ g.1, g.2) := rfl

theorem germ_substitution_up (π : Matrix (Fin n) (Fin r) Ω) (e : Fin r → Ω) : germ_linear_substitution π (up K e) = up K (π *ᵥ e) := by
  ext j
  · simp only [germ_linear_substitution_apply, up]
    exact (RingHom.map_mulVec (algebraMap Ω K) π e j).symm
  · rfl

theorem adjoint_representation_fst_eq_dot_product (κ : Fin r → Ω) (g : GermExpressionBound K r) : (lie_representation_of_adjoint_generation κ g).1 = (algebraMap Ω K ∘ κ) ⬝ᵥ g.1 := by
  simp [lie_representation_of_adjoint_generation, dotProduct, Algebra.smul_def]

theorem lie_representation_substitution (π : Matrix (Fin n) (Fin r) Ω) {κ : Fin r → Ω} {κ' : Fin n → Ω} (h : κ' ᵥ* π = κ)
    (g : GermExpressionBound K r) : lie_representation_of_adjoint_generation κ' (germ_linear_substitution π g) = lie_representation_of_adjoint_generation κ g := by
  ext
  · rw [adjoint_representation_fst_eq_dot_product, adjoint_representation_fst_eq_dot_product, germ_linear_substitution_apply, Matrix.dotProduct_mulVec, ← h]
    congr 1
    ext l
    exact (RingHom.map_vecMul (algebraMap Ω K) π κ' l).symm
  · rfl

end Maps
section AbsoluteValueExtensionPoint

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

def coordinate_pow_mem_of_homogeneous_system (b : AbsoluteValueExtensionPoint L t) : Ω := if 1 < b.1 t then t else 1

theorem abs_normalizer_eq_max (b : AbsoluteValueExtensionPoint L t) : b.1 (coordinate_pow_mem_of_homogeneous_system b) = max 1 (b.1 t) := by
  unfold coordinate_pow_mem_of_homogeneous_system
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · simp [max_eq_left (not_lt.1 h)]

theorem normalizing_coordinate_ne_zero (ht : t ≠ 0) (b : AbsoluteValueExtensionPoint L t) : coordinate_pow_mem_of_homogeneous_system b ≠ 0 := by
  unfold coordinate_pow_mem_of_homogeneous_system
  split_ifs <;> simp [ht]

theorem valuation_eq_max_one (ht : t ≠ 0) (b : AbsoluteValueExtensionPoint L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) :
    V.valuation (algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b)) = max 1 (V.valuation (algebraMap Ω K t)) := by
  rcases h with h | h
  · have h1 : V.valuation (algebraMap Ω K t) = 1 := by
      have hle := (V.valuation_le_one_iff _).2 (h t)
      have hinv := (V.valuation_le_one_iff _).2 (h t⁻¹)
      rw [map_inv₀, map_inv₀] at hinv
      have eva_108 : V.valuation (algebraMap Ω K t) ≠ 0 := by simp [ht]
      exact le_antisymm hle ((inv_le_one₀ (zero_lt_iff.2 eva_108)).1 hinv)
    unfold coordinate_pow_mem_of_homogeneous_system
    split_ifs <;> simp [h1]
  · unfold coordinate_pow_mem_of_homogeneous_system
    split_ifs with hb
    · have hn : algebraMap Ω K t ∉ V := fun m => (not_le.2 hb) ((h t).1 m)
      rw [← V.valuation_le_one_iff, not_le] at hn
      exact (max_eq_right hn.le).symm
    · have hm := (V.valuation_le_one_iff _).2 ((h t).2 (not_lt.1 hb))
      simp [max_eq_left hm]

theorem exceptional_set_iff_valuation_eq_max (hG : finite_fiber_dedekind_condition) [IsAlgClosed K] (V : ValuationSubring K) {τ : K}
    (hτ : V.valuation τ = max 1 (V.valuation (algebraMap Ω K t))) : GeneralPosition_1 (exi_113 K t) V τ := by
  refine ((hG K V).2.2.2 (Fin 2) ![1, algebraMap Ω K t] τ ?_).2 ?_
  · intro h
    simpa using congrFun h 0
  · rw [hτ]
    simp [Fin.univ_succ]

theorem general_position_mul_pow (hG : finite_fiber_dedekind_condition) [IsAlgClosed K] (V : ValuationSubring K) {D : is_metric_interpolant K} {u τ : K}
    (hu : GeneralPosition_1 D V u) (hτ : GeneralPosition_1 (exi_113 K t) V τ) (k : ℕ) : GeneralPosition_1 (D + (k : ℚ) • exi_113 K t) V (u * τ ^ k) :=
  (((hG K V).2.1 D u hu).2.2.2 _ _ (((hG K V).2.2.1 _ τ k).1 hτ)).1

theorem ne_zero_of_general_position (hG : finite_fiber_dedekind_condition) [IsAlgClosed K] (V : ValuationSubring K) {D : is_metric_interpolant K} {u : K}
    (hu : GeneralPosition_1 D V u) : u ≠ 0 := ((hG K V).2.1 D u hu).1

theorem div_mem_of_general_position (hG : finite_fiber_dedekind_condition) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : GeneralPosition_1 (exists_multiple_of_eigenvalue_mem s) V u) (i : ι) : s i / u ∈ V := by
  rw [← valuation_aeval_le_pow V (ne_zero_of_general_position hG V hu), ((hG K V).2.2.2 ι s u hs).1 hu]
  exact Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)

theorem exists_nonzero_coordinate_div_mem (hG : finite_fiber_dedekind_condition) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : GeneralPosition_1 (exists_multiple_of_eigenvalue_mem s) V u) : ∃ i, s i ≠ 0 ∧ u / s i ∈ V := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    (fun i => V.valuation (s i))
  have wed_100 := ((hG K V).2.2.2 ι s u hs).1 hu
  rw [hi] at wed_100
  have hsi : s i ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at wed_100
    exact ne_zero_of_general_position hG V hu wed_100
  exact ⟨i, hsi, (valuation_aeval_le_pow V hsi).1 wed_100.le⟩

theorem action_equivariant_and_weight_invariant {ρ : ℕ} {ν : AbsoluteValueExtensionPoint L t → (Fin ρ → Ω) → ℝ≥0} (h : is_bounded_subspace ν (⊤ : Submodule Ω (Fin ρ → Ω)))
    (b : AbsoluteValueExtensionPoint L t) (c : Ω) (v : Fin ρ → Ω) : ν b (c • v) = b.1 c * ν b v := by
  obtain ⟨r, e, he, h_loc_1051⟩ := h.1 b
  exact h_loc_1051.smul c (he ▸ Submodule.mem_top)

end AbsoluteValueExtensionPoint
section idempotent_transform_condition

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem normalizing_coordinate_valuation (hG : finite_fiber_dedekind_condition) [IsAlgClosed K] (ht : t ≠ 0) (b : AbsoluteValueExtensionPoint L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) (k : ℕ) :
    GeneralPosition_1 (exi_113 K t) V (algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b)) ∧ (algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b) ^ k)⁻¹ ∈ V ∧
      algebraMap Ω K t ^ k / algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b) ^ k ∈ V ∧ algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b) ≠ 0 := by
  have wed_100 := valuation_eq_max_one ht b V h
  have h0 : algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b) ≠ 0 := by simp [normalizing_coordinate_ne_zero ht b]
  refine ⟨exceptional_set_iff_valuation_eq_max hG V wed_100, ?_, ?_, h0⟩
  · rw [← V.valuation_le_one_iff, map_inv₀, map_pow, wed_100]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  · rw [← div_pow]
    exact pow_mem ((valuation_aeval_le_pow V h0).1 (wed_100 ▸ le_max_right _ _)) k

variable {ρ : ℕ} {ν : AbsoluteValueExtensionPoint L t → (Fin ρ → Ω) → ℝ≥0}

theorem normalized_smul_bound (h : is_bounded_subspace ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : AbsoluteValueExtensionPoint L t) {k : ℕ} {q : Fin ρ → Ω}
    (hq : ν b q ≤ max 1 (b.1 t) ^ k) : ν b ((coordinate_pow_mem_of_homogeneous_system b ^ k)⁻¹ • q) ≤ 1 := by
  have hpos : 0 < max 1 (b.1 t) ^ k := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) k
  rw [action_equivariant_and_weight_invariant h, map_inv₀, map_pow, abs_normalizer_eq_max]
  exact (inv_mul_le_iff₀ hpos).2 (by simpa using hq)

theorem coordinate_power_action_bound (h : is_bounded_subspace ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : AbsoluteValueExtensionPoint L t) (k : ℕ) {e : Fin ρ → Ω}
    (he : ν b e ≤ 1) : ν b (coordinate_pow_mem_of_homogeneous_system b ^ k • e) ≤ max 1 (b.1 t) ^ k := by
  rw [action_equivariant_and_weight_invariant h, map_pow, abs_normalizer_eq_max]
  exact mul_le_of_le_one_right (by positivity) he

theorem smul_up_cancel_normalizer (ht : t ≠ 0) (b : AbsoluteValueExtensionPoint L t) (k : ℕ) (u : K) (q : Fin ρ → Ω) :
    (u * algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b) ^ k) • up K ((coordinate_pow_mem_of_homogeneous_system b ^ k)⁻¹ • q) = u • up K q := by
  have h0 : algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b) ^ k ≠ 0 := pow_ne_zero _ (by simp [normalizing_coordinate_ne_zero ht b])
  rw [up_smul, smul_smul, map_inv₀, map_pow, mul_assoc, mul_inv_cancel₀ h0, mul_one]

end idempotent_transform_condition
section DifferentialExactness

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {n : ℕ}

theorem inverse_coordinate_pair {x : K} {A A' : Derivation ℤ K K} (hD : NormalizedDerivationPair L t x A A') (c : L) :
    det_linear_evaluations_eq_det_mul_det A A' (algebraMap Ω K (t - algebraMap L Ω c)) = ((algebraMap Ω K (t - algebraMap L Ω c))⁻¹, 0) := by
  have hA : A (algebraMap Ω K (t - algebraMap L Ω c)) = 1 := by
    rw [map_sub, A.map_sub, hD.map_of_equiv_add_smul, show algebraMap Ω K (algebraMap L Ω c) = algebraic_relation_of_cofinite_specializations Ω c from rfl, hD.const,
      sub_zero]
  have hA' : A' (algebraMap Ω K (t - algebraMap L Ω c)) = 0 := hD.vert _
  ext
  · show A _ / _ = _
    rw [hA, one_div]
  · show A' _ / _ = 0
    rw [hA', zero_div]

theorem lie_representation_smul_up (κ' : Fin n → Ω) (a : K) (q : Fin n → Ω) :
    lie_representation_of_adjoint_generation κ' (a • up K q) = (a * algebraMap Ω K (κ' ⬝ᵥ q), 0) := by
  ext
  · rw [adjoint_representation_fst_eq_dot_product, Prod.smul_fst]
    show (algebraMap Ω K ∘ κ') ⬝ᵥ (a • (algebraMap Ω K ∘ q)) = _
    rw [dotProduct_smul, RingHom.map_dotProduct, smul_eq_mul]
  · simp [lie_representation_of_adjoint_generation, up]

theorem lie_representation_smul_up_rescaled {x : K} {A A' : Derivation ℤ K K} (hD : NormalizedDerivationPair L t x A A') (c : L)
    (h : t - algebraMap L Ω c ≠ 0) {p : Ω} (hp : p ≠ 0) (k : ℕ) (κ' : Fin n → Ω) {u : K} (hu : u ≠ 0)
    (a : K) (q : Fin n → Ω) : lie_representation_of_adjoint_generation κ' (a • up K q) = ((a / u) * algebraMap Ω K
      (κ' ⬝ᵥ ((p ^ k)⁻¹ • q) * (t - algebraMap L Ω c))) •
        ((u * algebraMap Ω K p ^ k) • det_linear_evaluations_eq_det_mul_det A A' (algebraMap Ω K (t - algebraMap L Ω c))) := by
  have hp' : algebraMap Ω K p ≠ 0 := by simpa using hp
  have h' : algebraMap Ω K (t - algebraMap L Ω c) ≠ 0 := (map_ne_zero _).2 h
  rw [lie_representation_smul_up, inverse_coordinate_pair hD c]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, dotProduct_smul, map_mul, map_inv₀, map_pow]
    field_simp
  · simp

end DifferentialExactness
end weighted_integral_identity

open weighted_integral_identity in
theorem place_extension_condition_holds : place_extension_condition_5 := by
  intro exists_map_of_projective_relations transcendence_basis_specialization_step hG L Ω K _ _ _ _ _ t x hL hx A A' hD r n κ ν P G ι _ s CompatibleTorsionAction DefinableFormula hs h_loc_24376 π κ' ν' eventually_det_norm_controls_sum hle hκ exh_100
  have := hx.closed
  have ht : t ≠ 0 := fun h => hL.trans (h ▸ isAlgebraic_zero)
  have htc : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c h =>
    hL.trans (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)
  obtain ⟨k₀, hk⟩ := transcendence_basis_specialization_step.submodule_bound L Ω t hL (Fin n → Ω) ν' ⊤ eventually_det_norm_controls_sum
  obtain ⟨B, hB⟩ := hk k₀ le_rfl
  obtain ⟨Z, int_109⟩ := exh_100
  obtain ⟨Ψ, hΨ⟩ := h_loc_24376.log
  have hU := fun V : ValuationSubring K => transcendence_basis_specialization_step.under L Ω t hL K V
  refine ⟨P.image (π *ᵥ ·), G.image (germ_linear_substitution π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • germ_linear_substitution π g) ∪
    (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1), k₀, eventually_det_norm_controls_sum, ?_, h_loc_24376.flat, ?_⟩
  · intro b V hV
    obtain ⟨u, θ, y, hu, hθ, hy, hyV, p, h_loc_19534, ⟨c, p₀, hp₀, rfl⟩, w, hlo_136⟩ := h_loc_24376.shape b V hV
    obtain ⟨hlo_133, hinv, exists_spanning_coordinates, h_le_4907⟩ := normalizing_coordinate_valuation hG ht b V ((hU V).2 b hV) k₀
    have hu0 := ne_zero_of_general_position hG V hu
    set τ := algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b) with hτ
    let ψ : GermExpressionBound K r →ₗ[K] GermExpressionBound K n := τ ^ k₀ • germ_linear_substitution π
    have hψ : ∀ g, ψ g = τ ^ k₀ • germ_linear_substitution π g := fun g => rfl
    set G' := G.image (germ_linear_substitution π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • germ_linear_substitution π g) ∪
      (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1) with hG'
    have hgen : ∀ g ∈ G, ψ g ∈ (G' : Set (GermExpressionBound K n)) := by
      intro g hg
      rw [hψ, hτ]
      unfold coordinate_pow_mem_of_homogeneous_system
      split_ifs
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      · rw [map_one, one_pow, one_smul]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
    have valuation_transfer_of_weights : ∀ g ∈ Submodule.span V (G : Set (GermExpressionBound K r)), ψ g ∈ Submodule.span V (G' : Set (GermExpressionBound K n)) :=
      fun g hg => map_mem_span_range_3 ψ (fun g hg => Submodule.subset_span (hgen g hg)) hg
    refine ⟨u * τ ^ k₀, θ, y, general_position_mul_pow hG V hu hlo_133 k₀, hθ, hy, hyV, π *ᵥ (c • p₀), (hle b _).trans h_loc_19534,
      ⟨c, π *ᵥ p₀, Finset.mem_image_of_mem _ hp₀, Matrix.mulVec_smul π c p₀⟩,
      τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), ?_⟩
    have e1 : ∀ e, ψ (u • up K e) = (u * τ ^ k₀) • up K (π *ᵥ e) := fun e => by
      rw [hψ, map_smul, germ_substitution_up, smul_smul, mul_comm]
    have e2 : ψ ((u / y) • up K (c • p₀)) = (u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)) := by
      rw [hψ, map_smul, germ_substitution_up, smul_smul]
      congr 1
      ring
    have spe_100 : ψ (w, u * θ * y) = (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y) := by
      rw [hψ, germ_linear_substitution_apply]
      ext
      · rfl
      · simp only [Prod.smul_snd, smul_eq_mul]
        ring
    apply le_antisymm
    · rw [Submodule.span_le]
      have hT : ∀ g ∈ Submodule.span V (G : Set (GermExpressionBound K r)), ψ g ∈ Submodule.span V
          ((fun e => (u * τ ^ k₀) • up K e) '' {v | ν' b v ≤ 1} ∪
            {(u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)),
              (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y)}) := by
        intro g hg
        rw [hlo_136] at hg
        refine map_mem_span_range_3 ψ ?_ hg
        rintro g (⟨e, he, rfl⟩ | hg)
        · rw [e1]
          exact Submodule.subset_span (Or.inl ⟨π *ᵥ e, (hle b e).trans he, rfl⟩)
        · rcases hg with rfl | rfl
          · rw [e2]
            exact Submodule.subset_span (Or.inr (Or.inl rfl))
          · rw [spe_100]
            exact Submodule.subset_span (Or.inr (Or.inr rfl))
      intro g hg
      rw [hG', Finset.coe_union, Finset.coe_union] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : germ_linear_substitution π g₀ = (τ ^ k₀)⁻¹ • ψ g₀ := by
          rw [hψ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h_le_4907), one_smul]
        rw [SetLike.mem_coe, e]
        exact smul_mem_integral_differential_span hinv (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : algebraMap Ω K t ^ k₀ • germ_linear_substitution π g₀ = (algebraMap Ω K t ^ k₀ / τ ^ k₀) • ψ g₀ := by
          rw [hψ, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h_le_4907)]
        rw [SetLike.mem_coe, e]
        exact smul_mem_integral_differential_span exists_spanning_coordinates (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have h_loc_18040 := (Finset.mem_product.1 hq).1
        have e : s i • up K q = (s i / u) • ((u * τ ^ k₀) • up K ((coordinate_pow_mem_of_homogeneous_system b ^ k₀)⁻¹ • q)) := by
          rw [smul_up_cancel_normalizer ht b k₀ u q, smul_smul, div_mul_cancel₀ _ hu0]
        rw [SetLike.mem_coe, e]
        exact smul_mem_integral_differential_span (div_mem_of_general_position hG V hs hu i) (Submodule.subset_span (Or.inl
          ⟨_, normalized_smul_bound eventually_det_norm_controls_sum b ((hB b).1 q h_loc_18040).2, rfl⟩))
    · rw [Submodule.span_le]
      rintro g (⟨e, he, rfl⟩ | hg)
      · obtain ⟨i₀, hi₀, h_mem_1062⟩ := exists_nonzero_coordinate_div_mem hG V hs hu
        obtain ⟨a, ha, hae⟩ := (hB b).2 (coordinate_pow_mem_of_homogeneous_system b ^ k₀ • e) Submodule.mem_top (coordinate_power_action_bound eventually_det_norm_controls_sum b k₀ he)
        have hsum : (u * τ ^ k₀) • up K e =
            ∑ q ∈ B, algebraMap Ω K (a q) • ((u / s i₀) • (s i₀ • up K q)) := by
          simp_rw [smul_smul (u / s i₀), div_mul_cancel₀ _ hi₀, smul_comm _ u, ← Finset.smul_sum,
            ← up_sum_smul, ← hae, up_smul, smul_smul, map_pow]
          rfl
        show (u * τ ^ k₀) • up K e ∈ _
        rw [hsum]
        refine Submodule.sum_mem _ fun q hq => smul_mem_integral_differential_span (hV _ (ha q)) (smul_mem_integral_differential_span h_mem_1062 ?_)
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(q, i₀), Finset.mem_product.2 ⟨hq, Finset.mem_univ _⟩, rfl⟩)))
      · rcases hg with rfl | rfl
        · rw [SetLike.mem_coe, ← e2]
          exact valuation_transfer_of_weights _ (hlo_136 ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [SetLike.mem_coe, ← spe_100]
          exact valuation_transfer_of_weights _ (hlo_136 ▸ Submodule.subset_span (Or.inr (Or.inr rfl)))
  · refine ⟨Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)), ?_⟩
    intro V hV u' hu' g hg
    obtain ⟨b, hb⟩ := (hU V).1.1 hV
    obtain ⟨u, hu⟩ := (hG K V).1 (exists_multiple_of_eigenvalue_mem s)
    obtain ⟨hlo_133, hinv, exists_spanning_coordinates, h_le_4907⟩ := normalizing_coordinate_valuation hG ht b V ((hU V).2 b hb) k₀
    have hu0 := ne_zero_of_general_position hG V hu
    have h_ne_zero_415 := ne_zero_of_general_position hG V hu'
    set τ := algebraMap Ω K (coordinate_pow_mem_of_homogeneous_system b) with hτ
    have hgen := general_position_mul_pow hG V hu hlo_133 k₀
    have wed_100 : V.valuation u' = V.valuation (u * τ ^ k₀) := (((hG K V).2.1 _ _ hgen).2.2.1 u').1 hu'
    have aev_102 : ∀ (a : K) (S : Set K), S ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) →
        a / (u * τ ^ k₀) ∈ V → Submodule.span V ((fun f => a • det_linear_evaluations_eq_det_mul_det A A' f) '' S) ≤
          Submodule.span V ((fun f => u' • det_linear_evaluations_eq_det_mul_det A A' f) ''
            ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)))) := by
      intro a S hS ha
      refine span_scaled_differentials_le _ hS h_ne_zero_415 ?_
      have hm : u * τ ^ k₀ / u' ∈ V := (valuation_aeval_le_pow V h_ne_zero_415).1 wed_100.ge
      have e : a / u' = a / (u * τ ^ k₀) * (u * τ ^ k₀ / u') := by
        field_simp
      rw [e]
      exact mul_mem ha hm
    have h_loc_5081 : (Ψ : Set K) ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
      rw [Finset.coe_union]
      exact Set.subset_union_left
    simp only [Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [lie_representation_substitution π hκ]
      refine aev_102 u _ h_loc_5081 ?_ (hΨ V hV u hu g₀ hg₀)
      rw [div_mul_cancel_left₀ hu0]
      exact hinv
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [← adjoint_generation_eq, map_smul, adjoint_generation_eq, lie_representation_substitution π hκ]
      refine aev_102 (algebraMap Ω K t ^ k₀ * u) _ h_loc_5081 ?_ ?_
      · rw [mul_comm (algebraMap Ω K t ^ k₀) u, mul_div_mul_left _ _ hu0]
        exact exists_spanning_coordinates
      · refine map_mem_span_range_3 (algebraMap Ω K t ^ k₀ • (LinearMap.id : (K × K) →ₗ[K] K × K)) ?_
          (hΨ V hV u hu g₀ hg₀)
        rintro _ ⟨f, hf, rfl⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
    · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have h_loc_18040 := (Finset.mem_product.1 hq).1
      obtain ⟨c, h_loc_5869, hc⟩ := int_109 b
      have hm := hc _ (normalized_smul_bound eventually_det_norm_controls_sum b ((hB b).1 q h_loc_18040).2)
      rw [lie_representation_smul_up_rescaled hD c (htc c) (normalizing_coordinate_ne_zero ht b) k₀ κ' hu0 (s i) q]
      refine smul_mem_integral_differential_span (mul_mem (div_mem_of_general_position hG V hs hu i) (hb _ hm)) ?_
      refine aev_102 (u * τ ^ k₀) {algebraMap Ω K (t - algebraMap L Ω c)} ?_ ?_ (Submodule.subset_span ⟨_, rfl, rfl⟩)
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h_loc_5869)
      · rw [div_self (mul_ne_zero hu0 (pow_ne_zero _ h_le_4907))]
        exact one_mem V

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
