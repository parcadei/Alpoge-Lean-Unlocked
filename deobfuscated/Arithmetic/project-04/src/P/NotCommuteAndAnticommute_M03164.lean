module
public import P.UniformizationEqOfPeriod_M78313
public import P.EqOrNegOfCommute_M70547
public import P.PeriodDataGaloisCompatibility_M91751
public import P.FrameDetNeZero_M22491
public import P.TorsionMatrixCocycleUpToSign_M58005

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem exists_galois_lift [IsGalois ℚ L] (a b : F →+* L) :
    ∃ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b := by
  let χ : a.toRatAlgHom.fieldRange ≃ₐ[ℚ] b.toRatAlgHom.fieldRange :=
    (AlgHom.equivFieldRange a.toRatAlgHom).symm.trans (AlgHom.equivFieldRange b.toRatAlgHom)
  refine ⟨χ.liftNormal L, RingHom.ext fun y => ?_⟩
  have h := χ.liftNormal_commutes L (AlgHom.equivFieldRange a.toRatAlgHom y)
  have hχ : χ (AlgHom.equivFieldRange a.toRatAlgHom y) = AlgHom.equivFieldRange b.toRatAlgHom y := by
    simp [χ]
  rw [hχ] at h
  exact h

omit [NumberField F] in
private theorem det_galois_comp (f : Frame W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    (f.J ((s : L →+* L).comp a)).det = (f.J a).det := by
  have hS := frame_det_ne_zero f s a
  rcases f.galois_twisted_commutation s a with h | h
  · have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul] at h'
    exact mul_left_cancel₀ hS (by linear_combination -h')
  · have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_mul] at h'
    norm_num at h'
    exact mul_left_cancel₀ hS (by linear_combination -h')

private abbrev aut_mul_action_ring_hom : MulAction (L ≃ₐ[ℚ] L) (F →+* L) where
  smul s a := (s : L →+* L).comp a
  one_smul _ := RingHom.ext fun _ => rfl
  mul_smul _ _ _ := RingHom.ext fun _ => rfl

private def embedding_pair_stabilizer (a b : F →+* L) : Subgroup (L ≃ₐ[ℚ] L) :=
  letI := aut_mul_action_ring_hom (F := F) (L := L)
  MulAction.stabilizer (L ≃ₐ[ℚ] L) (a, b)

omit [NumberField F] in
private theorem mem_embedding_pair_stabilizer_iff {a b : F →+* L} {s : L ≃ₐ[ℚ] L} :
    s ∈ embedding_pair_stabilizer a b ↔ (s : L →+* L).comp a = a ∧ (s : L →+* L).comp b = b := by
  let _ := aut_mul_action_ring_hom (F := F) (L := L)
  exact MulAction.mem_stabilizer_iff.trans Prod.ext_iff

private theorem stabilizer_pair_index_le_sq (a b : F →+* L) {d : ℕ} (hd : finrank ℚ F ≤ d) :
    (embedding_pair_stabilizer a b).index ≤ d ^ 2 := by
  let _ := aut_mul_action_ring_hom (F := F) (L := L)
  have : Finite (F →+* L) := Finite.of_equiv _ (RingHom.equivRatAlgHom F L).symm
  have hc : Nat.card (F →+* L) ≤ d :=
    (Nat.card_congr (RingHom.equivRatAlgHom F L)).trans_le ((card_algHom_le_finrank ℚ F L).trans hd)
  change (MulAction.stabilizer (L ≃ₐ[ℚ] L) (a, b)).index ≤ d ^ 2
  rw [MulAction.index_stabilizer]
  calc (MulAction.orbit (L ≃ₐ[ℚ] L) (a, b)).ncard ≤ Nat.card ((F →+* L) × (F →+* L)) :=
        Set.ncard_le_card _
    _ = Nat.card (F →+* L) * Nat.card (F →+* L) := Nat.card_prod _ _
    _ ≤ d * d := Nat.mul_le_mul hc hc
    _ = d ^ 2 := (sq d).symm

private theorem finrank_fixed_field_eq_index [IsGalois ℚ L] (H : Subgroup (L ≃ₐ[ℚ] L)) :
    finrank ℚ (IntermediateField.fixedField H) = H.index := by
  have h2 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) L
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [IntermediateField.finrank_fixedField_eq_card H, ← IsGalois.card_aut_eq_finrank ℚ L,
    ← H.card_mul_index] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans (mul_comm _ _))

private theorem not_commute_and_anticommute (hp : p ≠ 2) {A J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) (blo_104 : J.det ≠ 0) (h₁ : A * J = J * A) (h₂ : A * J = -(J * A)) : False := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have h0 : (2 : ZMod p) • (J * A) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h₁]
    rw [h₂, neg_add_cancel]
  have hme_112 : J * A = 0 := (smul_eq_zero.mp h0).resolve_left h2
  have h' := congrArg Matrix.det hme_112
  rw [Matrix.det_mul, Matrix.det_zero] at h'
  exact mul_ne_zero blo_104 hA h'

private theorem sign_commute_conjugate {T Y g J : Matrix (Fin 2) (Fin 2) (ZMod p)} {k : ZMod p}
    (hT : T.det ≠ 0) (hY : Y.det ≠ 0) (h : T * Y = k • (Y * g))
    (hn : T * J = J * T ∨ T * J = -(J * T)) :
    g * (Y⁻¹ * J * Y) = Y⁻¹ * J * Y * g ∨ g * (Y⁻¹ * J * Y) = -(Y⁻¹ * J * Y * g) := by
  have h_mem_1021 : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have h_le_3682 : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y h_mem_1021
  have h_loc_6919 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y h_mem_1021
  have hk : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_zero] at h'
    exact mul_ne_zero hT hY h'
  have hg : g = k⁻¹ • (Y⁻¹ * T * Y) := by
    rw [Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, h_le_3682, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hk, one_smul]
  have hc : ∀ X Z : Matrix (Fin 2) (Fin 2) (ZMod p), Y⁻¹ * X * Y * (Y⁻¹ * Z * Y) = Y⁻¹ * (X * Z) * Y := by
    intro X Z
    rw [show Y⁻¹ * X * Y * (Y⁻¹ * Z * Y) = Y⁻¹ * X * (Y * Y⁻¹) * Z * Y by simp only [Matrix.mul_assoc],
      h_loc_6919, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hg, Matrix.smul_mul, Matrix.mul_smul, hc, hc]
  rcases hn with hn | hn
  · left
    rw [hn]
  · right
    rw [hn, Matrix.mul_neg, Matrix.neg_mul, smul_neg]

private theorem projective_matrix_product_condition (hp : p ≠ 2) {Γ : Type} [Group Γ]
    (g : Γ → Matrix (Fin 2) (Fin 2) (ZMod p)) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (blo_104 : J.det ≠ 0)
    (hg : ∀ s, (g s).det ≠ 0)
    (hmul : ∀ s t, ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ g (s * t) = ε • (g s * g t))
    (hn : ∀ s, g s * J = J * g s ∨ g s * J = -(J * g s)) :
    ∃ K : Subgroup Γ, K.index ≤ 2 ∧ ∀ s ∈ K, g s * J = J * g s := by
  have h_loc_12429 : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = J * A → C * J = J * C →
      A * C * J = J * (A * C) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hNN : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = -(J * A) → C * J = -(J * C) →
      A * C * J = J * (A * C) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  have h_le_1955 : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = J * A → C * J = -(J * C) →
      A * C * J = -(J * (A * C)) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have h_loc_10562 : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = -(J * A) → C * J = J * C →
      A * C * J = -(J * (A * C)) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.neg_mul, Matrix.mul_assoc]
  have hsC : ∀ (ε : ZMod p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)), A * J = J * A →
      ε • A * J = J * (ε • A) := by
    intro ε A hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  have hsN : ∀ (ε : ZMod p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)), A * J = -(J * A) →
      ε • A * J = -(J * (ε • A)) := by
    intro ε A hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_neg]
  have hex : ∀ s, g s * J = J * g s → g s * J = -(J * g s) → False := fun s h₁ h₂ =>
    not_commute_and_anticommute hp (hg s) blo_104 h₁ h₂
  have h_loc_18431 : ∀ s t, (g s * J = J * g s ↔ g t * J = J * g t) → g (s * t) * J = J * g (s * t) := by
    intro s t hst
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    rcases hn s with hs | hs
    · exact hsC ε _ (h_loc_12429 _ _ hs (hst.mp hs))
    · rcases hn t with ht | ht
      · exact (hex s (hst.mpr ht) hs).elim
      · exact hsC ε _ (hNN _ _ hs ht)
  have h_loc_23942 : ∀ s t, g s * J = J * g s → g t * J = -(J * g t) →
      g (s * t) * J = -(J * g (s * t)) := by
    intro s t hs ht
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    exact hsN ε _ (h_le_1955 _ _ hs ht)
  have h_loc_16863 : ∀ s t, g s * J = -(J * g s) → g t * J = J * g t →
      g (s * t) * J = -(J * g (s * t)) := by
    intro s t hs ht
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    exact hsN ε _ (h_loc_10562 _ _ hs ht)
  have h1 : g 1 * J = J * g 1 := by
    have h := h_loc_18431 1 1 Iff.rfl
    rwa [one_mul] at h
  have hinv : ∀ s, g s⁻¹ * J = J * g s⁻¹ ↔ g s * J = J * g s := by
    intro s
    constructor
    · intro h
      rcases hn s with hs | hs
      · exact hs
      · have h' := h_loc_23942 s⁻¹ s h hs
        rw [inv_mul_cancel] at h'
        exact (hex 1 h1 h').elim
    · intro h
      rcases hn s⁻¹ with hs | hs
      · exact hs
      · have h' := h_loc_16863 s⁻¹ s hs h
        rw [inv_mul_cancel] at h'
        exact (hex 1 h1 h').elim
  let K : Subgroup Γ :=
    { carrier := {s | g s * J = J * g s}
      mul_mem' := fun {s t} hs ht => h_loc_18431 s t (iff_of_true hs ht)
      one_mem' := h1
      inv_mem' := fun {s} hs => (hinv s).mpr hs }
  refine ⟨K, ?_, fun s hs => hs⟩
  by_cases szp_100 : ∀ s, g s * J = J * g s
  · rw [show K = ⊤ from eq_top_iff.mpr fun s _ => szp_100 s, Subgroup.index_top]
    norm_num
  push Not at szp_100
  obtain ⟨x, hx⟩ := szp_100
  have hsurj : Function.Surjective fun c : Bool => cond c (x : Γ ⧸ K) ((1 : Γ) : Γ ⧸ K) := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    by_cases hy : g y * J = J * g y
    · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
      show g (1⁻¹ * y) * J = J * g (1⁻¹ * y)
      rw [inv_one, one_mul]
      exact hy
    · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
      exact h_loc_18431 _ _ (iff_of_false (fun h => hx ((hinv x).mp h)) hy)
  rw [Subgroup.index_eq_card]
  calc Nat.card (Γ ⧸ K) ≤ Nat.card Bool := Nat.card_le_card_of_surjective _ hsurj
    _ = 2 := by simp

private theorem large_prime_embedding_comparison {B : ℕ → ℕ} (hB : elliptic_bound_condition B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (hj : jInv_1 W ≠ 0) (hj' : jInv_1 W ≠ 1728) (commute_adjoin_of_commute_pow : weierstrass_curve_condition_1 W) {d : ℕ}
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (h_monic_25 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L)
    {Y : Matrix (Fin 2) (Fin 2) (ZMod p)} (hY : Y.det ≠ 0)
    (hrel : ∀ s ∈ embedding_pair_stabilizer a b, ∃ k : ZMod p, f.S s b * Y = k • (Y * f.S s a)) :
    Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y) := by
  have := f.exists_galois_extension_of_solution
  have hp2 : p ≠ 2 := by omega
  have h_mem_1021 : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hY)
  have h_le_3682 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY)
  have h_le_4400 : (f.J b).det = (f.J a).det := by
    obtain ⟨s₀, rfl⟩ := exists_galois_lift a b
    exact det_galois_comp f s₀ a
  have blo_104 : ∀ c, (f.J c).det ≠ 0 := fun c => by simpa using (f.weierstrass_properties_1 c).2 0
  have h_loc_2124 : (Y⁻¹ * f.J b * Y).det = (f.J a).det := by rw [Matrix.det_conj' h_mem_1021, h_le_4400]
  have h_loc_4935 : zmod_two_by_two_matrix_condition (Y⁻¹ * f.J b * Y) := by
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_le_3682, Matrix.one_mul]
      exact (f.weierstrass_properties_1 b).1
    · rw [Matrix.det_conj' h_mem_1021]
      exact (f.weierstrass_properties_1 b).2 x
  have hG : ∀ s : embedding_pair_stabilizer a b, (s : L →+* L).comp a = a ∧ (s : L →+* L).comp b = b :=
    fun s => mem_embedding_pair_stabilizer_iff.mp s.2
  have hmul : ∀ s t : embedding_pair_stabilizer a b, ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S ↑(s * t) a = ε • (f.S s a * f.S t a) := by
    intro s t
    obtain ⟨ε, hε, h⟩ := torsion_matrix_cocycle_up_to_sign f hj hj' hp s t a
    rw [(hG t).1] at h
    exact ⟨ε, hε, h⟩
  obtain ⟨K₁, hK₁, h_arg_2004⟩ := projective_matrix_product_condition hp2 (fun s : embedding_pair_stabilizer a b => f.S s a)
    (f.J a) (blo_104 a) (fun s => frame_det_ne_zero f s a) hmul fun s => by
      have h := f.galois_twisted_commutation s a
      rwa [(hG s).1] at h
  obtain ⟨K₂, hK₂, h_arg_4346⟩ := projective_matrix_product_condition hp2 (fun s : embedding_pair_stabilizer a b => f.S s a)
    (Y⁻¹ * f.J b * Y) (h_loc_2124 ▸ blo_104 a) (fun s => frame_det_ne_zero f s a) hmul fun s => by
      obtain ⟨k, hk⟩ := hrel s s.2
      have h := f.galois_twisted_commutation s b
      rw [(hG s).2] at h
      exact sign_commute_conjugate (frame_det_ne_zero f s b) hY hk h
  have h_loc_23133 : ((K₁ ⊓ K₂).map (embedding_pair_stabilizer a b).subtype).index ≤ 4 * d ^ 2 := by
    rw [Subgroup.index_map_subtype]
    calc (K₁ ⊓ K₂).index * (embedding_pair_stabilizer a b).index ≤ (2 * 2) * d ^ 2 :=
          Nat.mul_le_mul (Subgroup.index_inf_le.trans (Nat.mul_le_mul hK₁ hK₂))
            (stabilizer_pair_index_le_sq a b hd)
      _ = 4 * d ^ 2 := by norm_num
  have exists_weighted_homogeneous_monic_relation : finrank ℚ (IntermediateField.fixedField ((K₁ ⊓ K₂).map (embedding_pair_stabilizer a b).subtype)) ≤
      60 * d ^ 2 := by
    rw [finrank_fixed_field_eq_index]
    omega
  by_cases aev_102 : ∀ s ∈ (K₁ ⊓ K₂).map (embedding_pair_stabilizer a b).subtype, is_scalar_matrix (f.S s a)
  · exfalso
    have h := torsion_action_of_fixes_embedding hB f hΔ hj hj' commute_adjoin_of_commute_pow hp a _
      (fun s hs => ⟨(mem_embedding_pair_stabilizer_iff.mp (Subgroup.map_subtype_le _ hs)).1, aev_102 s hs⟩) exists_weighted_homogeneous_monic_relation
    omega
  push Not at aev_102
  obtain ⟨_, hs, hns⟩ := aev_102
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := Subgroup.mem_map.mp hs
  rcases eq_or_neg_of_commute hp2 (f.weierstrass_properties_1 a) h_loc_4935 h_loc_2124 (h_arg_2004 t ht₁) (h_arg_4346 t ht₂)
    hns with h | h
  · left
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_le_3682, Matrix.one_mul]
  · right
    rw [← neg_neg (f.J a), ← h, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_le_3682,
      Matrix.one_mul]

theorem large_prime_pair_relation {B : ℕ → ℕ} (hB : elliptic_bound_condition B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv_1 W ≠ 0) (hj' : jInv_1 W ≠ 1728) (commute_adjoin_of_commute_pow : weierstrass_curve_condition_1 W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (h_monic_25 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (h_le_5730 : PrescribedLocalFactors X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, PrescribedLocalFactors X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0) :
    X₀.map ((↑) : ℤ → ZMod p) * f.J a = f.J b * X₀.map ((↑) : ℤ → ZMod p) ∨ X₀.map ((↑) : ℤ → ZMod p) * f.J a = -(f.J b * X₀.map ((↑) : ℤ → ZMod p)) := by
  refine large_prime_embedding_comparison hB f hΔ hj hj' commute_adjoin_of_commute_pow hd hp h_monic_25 a b hY fun s hs => ?_
  obtain ⟨hsa, qua_113⟩ := mem_embedding_pair_stabilizer_iff.mp hs
  have hX' : PrescribedLocalFactors X₀ (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
    rw [hsa, qua_113]
    exact h_le_5730
  obtain ⟨k, hk⟩ := galois_transport_local_factors f hΔ hj hj' hp s a b h_le_5730 (by rw [hsa, qua_113]; exact hgen)
  exact ⟨k, hk⟩

end Corollaries_1.SubspaceDegree
