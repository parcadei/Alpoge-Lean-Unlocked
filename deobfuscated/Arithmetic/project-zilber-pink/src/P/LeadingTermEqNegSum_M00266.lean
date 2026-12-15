module
public import P.PrincipalPartBasisAndMembership_M57117
public import P.PowUnit_M38715
public import P.TransformMemOfMem_M65676
public import P.MapAddLeSup_M69789
public import P.PowUnit_M60539
public import P.DomainMul_M02695
public import P.RelTriangle_M51352

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem frame_base_change_sub {P N : ℕ} {a b : O} (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ derivation_frame_base_change ω (a • (1 : Matrix κ κ O)) k i - derivation_frame_base_change ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [derivation_frame_base_change, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem scalar_subobject_transform_mono (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') : scalar_subobject_transform T ω a S ≤ scalar_subobject_transform T ω a S' :=
  int_102.Sub.map_monomial_1 _ h

theorem scalar_transform_sup (a : O) (S S' : T.Sub (κ × D)) :
    scalar_subobject_transform T ω a (S ⊔ S') = scalar_subobject_transform T ω a S ⊔ scalar_subobject_transform T ω a S' :=
  int_102.Sub.subspace_correspondence_map_sup _ _ _

theorem scalar_transform_zero_1 (S : T.Sub (κ × D)) : scalar_subobject_transform T ω (0 : O) S = ⊥ := by
  have e : derivation_frame_base_change ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [derivation_frame_base_change]
  simp only [scalar_subobject_transform, block_matrix_image, e, int_102.Sub.map_zero_matrix]

theorem scalar_transform_mul_1 (a b : O) (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω a (scalar_subobject_transform T ω b S) = scalar_subobject_transform T ω (a * b) S := by
  classical
  have e : derivation_frame_base_change ω (a • (1 : Matrix κ κ O)) * derivation_frame_base_change ω (b • (1 : Matrix κ κ O)) = derivation_frame_base_change ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← domain_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [scalar_subobject_transform, block_matrix_image, int_102.Sub.ring_map_comp_compatible, e]

theorem le_sup_scalar_transforms (a b : O) (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ scalar_subobject_transform T ω a X ⊔ scalar_subobject_transform T ω b X := by
  classical
  have h1 : derivation_frame_base_change ω (a • (1 : Matrix κ κ O)) + derivation_frame_base_change ω (b • (1 : Matrix κ κ O)) = 1 := by
    rw [← equivariant_domain_closed_under_addition, ← add_smul, hab, one_smul, equivariant_domain_map_of_growth]
  rw [int_102.Sub.subobject_le_iff]
  intro x hx
  refine int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.mpr ⟨_, int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨x, hx, rfl⟩, _, int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨x, hx, rfl⟩, ?_⟩
  letI : Module ℤ T.W := T.mod
  rw [← witt_action_add, h1, one_matrix_action]

theorem padic_val_prime_pow_2 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem adic_condition_one_sub {P : ℕ} {ε : ℕ → O} (hε : adic_sequence_condition P ε) : adic_sequence_condition P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1; ring
  · convert neg_mem (hε N).2 using 1; ring

theorem sup_inf_modular {ι : Type} [Fintype ι] {X Z : T.Sub ι} (Y : T.Sub ι) (h : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
  rw [int_102.Sub.subobject_le_iff]
  intro x hx
  obtain ⟨hxy, hz⟩ := int_102.Sub.mem_inf_iff_1.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.mp hxy
  have h_le_6652 : b ∈ Z.1 := by
    have := sub_mem hz ((int_102.Sub.subobject_le_iff.mp h) a ha)
    rwa [add_sub_cancel_left] at this
  exact int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.mpr ⟨a, ha, b, int_102.Sub.mem_inf_iff_1.mpr ⟨hb, h_le_6652⟩, rfl⟩

theorem scalar_transform_le_power {P : Nat.Primes} (hT : T.matrix_measure_condition P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (wed_100 : subobject_family_compatible T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_subobject_transform T ω a (v κ) ≤ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ scalar_subobject_transform T ω (η N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) := by
    rw [← ((wed_100 κ).2 N)]; exact le_sup_left
  refine (scalar_subobject_transform_mono T ω a h1).trans ?_
  rw [scalar_transform_sup, scalar_transform_mul_1]
  refine sup_le ?_ (FiniteMatrixBounds_1.map_scaled_power_le (T := T) (N : ℝ) (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))))
  have h2 := PolynomialMatrixMethods.map_le_sup_of_congruence (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := derivation_frame_base_change ω ((a * η N) • (1 : Matrix κ κ O))) (t' := derivation_frame_base_change ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => frame_base_change_sub ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_prime_pow_2] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := scalar_transform_zero_1 T ω (T.o.pow (κ × D))
  simp only [scalar_subobject_transform, block_matrix_image] at h3
  rw [h3]
  exact bot_le

theorem compatible_family_comparison {P : Nat.Primes} (hT : T.matrix_measure_condition P) {η η' : ℕ → O}
    (hsum : ∀ N, η N + η' N = 1) (height_bound_prod : ∀ N, η N * η' N ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {v v' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (wed_100 : subobject_family_compatible T ω η v)
    (hv' : subobject_family_compatible T ω η' v') (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_2445 : indexed_submodule_condition T ω S) :
    (S ⊔ v' κ) ⊓ v κ ≤ S := by
  have hmem : (S ⊔ v' κ) ⊓ v κ ∈ T.C (κ × D) :=
    (T.C _).inf_mem ((T.C _).sup_mem hS (hv' κ).1) (wed_100 κ).1
  refine Closed_1.le_of_forall_le_sup hmem hS fun N => ?_
  refine (le_sup_scalar_transforms T ω (η N) (η' N) (hsum N) _).trans (sup_le ?_ ?_)
  · refine (scalar_subobject_transform_mono T ω _ inf_le_left).trans ?_
    rw [scalar_transform_sup]
    exact sup_le_sup (h_mem_2445 _) (scalar_transform_le_power T ω hT hv' _ N (height_bound_prod N))
  · exact ((scalar_subobject_transform_mono T ω _ inf_le_right).trans
      (scalar_transform_le_power T ω hT wed_100 _ N (by rw [mul_comm]; exact height_bound_prod N))).trans le_sup_right

theorem leading_term_eq_neg_sum {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_2445 : indexed_submodule_condition T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    convert neg_mem (hε N).1 using 1; ring
  have hA := compatible_family_comparison T ω hT (η := ε) (η' := fun N => 1 - ε N)
    (fun N => add_sub_cancel _ _) p1 hu hu' S hS h_mem_2445
  have hB := compatible_family_comparison T ω hT (η := fun N => 1 - ε N) (η' := ε)
    (fun N => sub_add_cancel _ _) (fun N => by rw [mul_comm]; exact p1 N) hu' hu S hS h_mem_2445
  have hc : (u κ ⊔ u' κ).1 = (T.o.pow (κ × D)).1 :=
    congrArg Subtype.val (compatible_subobjects_complementary T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rw [int_102.Sub.subobject_le_iff]
  intro x hx
  have hxo : x ∈ (u κ ⊔ u' κ).1 := by
    rw [hc]; exact hSo hx
  obtain ⟨y, hy, z, hz, rfl⟩ := int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.mp hxo
  have hyS : y ∈ S.1 := hA (int_102.Sub.mem_inf_iff_1.mpr
    ⟨int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.mpr ⟨y + z, hx, -z, neg_mem hz, by abel⟩, hy⟩)
  have h_mem_158 : z ∈ S.1 := hB (int_102.Sub.mem_inf_iff_1.mpr
    ⟨int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.mpr ⟨y + z, hx, -y, neg_mem hy, by abel⟩, hz⟩)
  exact int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.mpr ⟨y, int_102.Sub.mem_inf_iff_1.mpr ⟨hyS, hy⟩, z, int_102.Sub.mem_inf_iff_1.mpr ⟨h_mem_158, hz⟩, rfl⟩

theorem adic_subobject_compatibility {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_2445 : indexed_submodule_condition T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_loc_20007 : indexed_submodule_condition T ω S') (h_le_1764 : S' ≤ T.o.pow (κ × D)) :
    (S ⊔ S') ⊓ u κ = (S ⊓ u κ) ⊔ (S' ⊓ u κ) := by
  have hc := compatible_subobjects_complementary T ω hT hε hu hu' (κ := κ)
  have e1 := leading_term_eq_neg_sum T ω hT hε hu hu' S hS h_mem_2445 hSo
  have e2 := leading_term_eq_neg_sum T ω hT hε hu hu' S' hS' h_loc_20007 h_le_1764
  have hX : (S ⊓ u κ) ⊔ (S' ⊓ u κ) ≤ u κ := sup_le inf_le_right inf_le_right
  have hY : ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) ⊓ u κ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans
      (le_of_eq (by rw [inf_comm, hc.2])))
  have spe_100 : S ⊔ S' = ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊔ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) := by
    conv_lhs => rw [e1, e2]
    exact sup_sup_sup_comm _ _ _ _
  rw [spe_100, sup_inf_modular T _ hX, hY, sup_bot_eq]

theorem compatible_family_matrix_transform {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u')
    (t : Matrix κ' κ O) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_2445 : indexed_submodule_condition T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    block_matrix_image T ω t S ⊓ u κ' = block_matrix_image T ω t (S ⊓ u κ) := by
  have hc := compatible_subobjects_complementary T ω hT hε hu hu' (κ := κ')
  have e1 := leading_term_eq_neg_sum T ω hT hε hu hu' S hS h_mem_2445 hSo
  have hX : block_matrix_image T ω t (S ⊓ u κ) ≤ u κ' :=
    (int_102.Sub.map_monomial_1 _ inf_le_right).trans (block_image_le T ω hT hε hu t)
  have hY : block_matrix_image T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (int_102.Sub.map_monomial_1 _ inf_le_right).trans (block_image_le T ω hT (adic_condition_one_sub hε) hu' t)
  have e2 : block_matrix_image T ω t S = block_matrix_image T ω t (S ⊓ u κ) ⊔ block_matrix_image T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [e1]
    exact int_102.Sub.subspace_correspondence_map_sup _ _ _
  have spe_100 : block_matrix_image T ω t (S ⊓ u' κ) ⊓ u κ' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ hY).trans (le_of_eq (by rw [inf_comm, hc.2])))
  rw [e2, sup_inf_modular T _ hX, spe_100, sup_bot_eq]

theorem compatible_subobject_comparison_1 {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_2445 : indexed_submodule_condition T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_loc_20007 : indexed_submodule_condition T ω S') (h_le_1764 : S' ≤ T.o.pow (κ × D)) (hle : S' ≤ S) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hc := (compatible_subobjects_complementary T ω hT hε hu hu' (κ := κ)).2
  have analytic_comparison_of_trace : ∀ {A B : T.Sub (κ × D)}, A ≤ u κ → B ≤ u' κ → A ⊓ B = ⊥ := fun hA hB =>
    eq_bot_iff.mpr ((inf_le_inf hA hB).trans (le_of_eq hc))
  have h_loc_12064 : S' ⊓ u κ ≤ S ⊓ u κ := inf_le_inf_right _ hle
  have h_loc_7458 : S' ⊓ u' κ ≤ S ⊓ u' κ := inf_le_inf_right _ hle
  have h_loc_19590 : (S ⊓ u' κ) ⊓ (S ⊓ u κ) = ⊥ := by rw [inf_comm]; exact analytic_comparison_of_trace inf_le_right inf_le_right
  have h_loc_12818 : (S' ⊓ u κ) ⊓ (S ⊓ u' κ) = ⊥ := analytic_comparison_of_trace inf_le_right inf_le_right
  have e1 := leading_term_eq_neg_sum T ω hT hε hu hu' S hS h_mem_2445 hSo
  have e2 := leading_term_eq_neg_sum T ω hT hε hu hu' S' hS' h_loc_20007 h_le_1764
  have a1 : (S ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u κ) ⊔ ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) := by
    rw [← sup_assoc, sup_eq_left.mpr h_loc_12064]
  have a2 : (S' ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u' κ) ⊔ ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
    rw [sup_left_comm, sup_eq_left.mpr h_loc_7458]
  have c1 : T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) = T.rel (S ⊓ u κ) (S' ⊓ u κ) := by
    rw [a1, MatrixSubspaces_1.rel_sup_right_1]
    refine MatrixSubspaces_1.rel_eq_of_inf_eq _ ?_
    rw [inf_comm, sup_inf_modular T _ h_loc_12064, h_loc_19590, sup_bot_eq, inf_eq_right.mpr h_loc_12064]
  have c2 : T.rel ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) =
      T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
    rw [a2, MatrixSubspaces_1.rel_sup_right_1]
    refine MatrixSubspaces_1.rel_eq_of_inf_eq _ ?_
    rw [inf_comm, sup_comm, sup_inf_modular T _ h_loc_7458, h_loc_12818, sup_bot_eq, inf_eq_right.mpr h_loc_7458]
  calc T.rel S S' = T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
        rw [← e1, ← e2]
    _ = _ := T.rel_add (sup_le_sup_left h_loc_7458 _) (sup_le_sup_right h_loc_12064 _)
    _ = _ := by rw [c1, c2]

theorem compatible_subobject_comparison {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_2445 : indexed_submodule_condition T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_loc_20007 : indexed_submodule_condition T ω S') (h_le_1764 : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hI : S ⊓ S' ∈ T.C (κ × D) := (T.C _).inf_mem hS hS'
  have hIs : indexed_submodule_condition T ω (S ⊓ S') := fun a =>
    (int_102.Sub.map_inf_le_1 _ S S').trans (inf_le_inf (h_mem_2445 a) (h_loc_20007 a))
  have tendsto_inv_pow_at_top_zero : T.rel S S' = T.rel S (S ⊓ S') := MatrixSubspaces_1.rel_eq_of_inf_eq _ (by rw [← inf_assoc, inf_idem])
  have r1 : ∀ v : T.Sub (κ × D), T.rel (S ⊓ v) (S' ⊓ v) = T.rel (S ⊓ v) ((S ⊓ S') ⊓ v) := fun v =>
    MatrixSubspaces_1.rel_eq_of_inf_eq _ (by rw [inf_assoc S S' v, ← inf_assoc (S ⊓ v) S, inf_right_comm S v S, inf_idem])
  rw [tendsto_inv_pow_at_top_zero, r1 (u κ), r1 (u' κ)]
  exact compatible_subobject_comparison_1 T ω hT hε hu hu' S (S ⊓ S') hS h_mem_2445 hSo hI hIs (inf_le_left.trans hSo) inf_le_left

end com_125.Field
