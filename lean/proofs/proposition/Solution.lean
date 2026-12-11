import Target

open Finset

private abbrev Point := ℤ × ℤ

private def steps : Finset Point := {(1, 0), (-1, 0), (0, 1), (0, -1)}

private def shift (p d : Point) : Point := (p.1 + d.1, p.2 + d.2)

private def clusterConnected (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S,
    Relation.ReflTransGen (fun a b =>
      a ∈ S ∧ b ∈ S ∧ ∃ d ∈ steps, shift a d = b) p q

private def neighbors (S : Finset Point) (d : Point) : Finset Point :=
  S.filter fun p => shift p d ∈ S

private def squares (S : Finset Point) : Finset Point :=
  S.filter fun p => shift p (1, 0) ∈ S ∧ shift p (0, 1) ∈ S ∧ shift p (1, 1) ∈ S

private def boundary (S : Finset Point) : ℕ :=
  ((S ×ˢ steps).filter fun pd => shift pd.1 pd.2 ∉ S).card

private theorem card_neighbors_reverse (S : Finset Point) (d : Point) :
    (neighbors S (-d.1, -d.2)).card = (neighbors S d).card := by
  have cancelForward (p : Point) : shift (shift p d) (-d.1, -d.2) = p := by
    simp [shift]
  have cancelBackward (p : Point) : shift (shift p (-d.1, -d.2)) d = p := by
    simp [shift]
  symm
  apply Finset.card_bij' (fun p _ => shift p d) (fun p _ => shift p (-d.1, -d.2))
  · intro p hp
    simp only [neighbors, mem_filter] at hp ⊢
    exact ⟨hp.2, by simpa only [cancelForward] using hp.1⟩
  · intro p hp
    simp only [neighbors, mem_filter] at hp ⊢
    exact ⟨hp.2, by simpa only [cancelBackward] using hp.1⟩
  · intro p _
    exact cancelForward p
  · intro p _
    exact cancelBackward p

private theorem boundary_count (S : Finset Point) :
    boundary S + 2 * ((neighbors S (1, 0)).card + (neighbors S (0, 1)).card) = 4 * S.card := by
  classical
  let present := (S ×ˢ steps).filter fun pd => shift pd.1 pd.2 ∈ S
  have hall : present.card + boundary S = 4 * S.card := by
    unfold present boundary
    rw [card_filter_add_card_filter_not, card_product]
    have h : steps.card = 4 := by decide
    rw [h, Nat.mul_comm]
  have hsum : present.card = ∑ d ∈ steps, (neighbors S d).card := by
    unfold present neighbors
    simp only [card_eq_sum_ones, sum_filter, sum_product]
    exact Finset.sum_comm
  have hwest := card_neighbors_reverse S (1, 0)
  have hsouth := card_neighbors_reverse S (0, 1)
  norm_num at hwest hsouth
  have hsteps : ∑ d ∈ steps, (neighbors S d).card =
      (neighbors S (1, 0)).card + (neighbors S (-1, 0)).card +
      (neighbors S (0, 1)).card + (neighbors S (0, -1)).card := by
    unfold steps
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    ac_rfl
  rw [hsum, hsteps, hwest, hsouth] at hall
  omega

private theorem projection_bound (S : Finset Point) :
    (S.image Prod.snd).card + (neighbors S (1, 0)).card ≤ S.card := by
  classical
  let terminal := S.filter fun p => shift p (1, 0) ∉ S
  have hsum : (neighbors S (1, 0)).card + terminal.card = S.card :=
    card_filter_add_card_filter_not _
  suffices (S.image Prod.snd).card ≤ terminal.card by omega
  apply card_le_card_of_surjOn Prod.snd
  intro y hy
  change y ∈ S.image Prod.snd at hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  let row := S.filter fun r => r.2 = p.2
  let coordinates := row.image Prod.fst
  have hnonempty : coordinates.Nonempty := ⟨p.1, mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩, rfl⟩⟩
  obtain ⟨q, hq, hqmax⟩ := mem_image.mp (Finset.max'_mem coordinates hnonempty)
  obtain ⟨hqS, hqy⟩ := mem_filter.mp hq
  refine ⟨q, mem_filter.mpr ⟨hqS, ?_⟩, hqy⟩
  intro hnext
  have hmem : (shift q (1, 0)).1 ∈ coordinates :=
    mem_image.mpr ⟨_, mem_filter.mpr ⟨hnext, by simpa [shift] using hqy⟩, rfl⟩
  have hle := Finset.le_max' coordinates _ hmem
  change q.1 + 1 ≤ coordinates.max' hnonempty at hle
  omega

private theorem projection_bound_column (S : Finset Point) :
    (S.image Prod.fst).card + (neighbors S (0, 1)).card ≤ S.card := by
  classical
  have h := projection_bound (S.map (Equiv.prodComm ℤ ℤ).toEmbedding)
  rw [Finset.map_eq_image] at h
  have hproj : (S.image Prod.swap).image Prod.snd = S.image Prod.fst := Finset.image_image
  change ((S.image Prod.swap).image Prod.snd).card +
    (neighbors (S.image Prod.swap) (1, 0)).card ≤ (S.image Prod.swap).card at h
  rw [hproj] at h
  have hneighbors : neighbors (S.image Prod.swap) (1, 0) = (neighbors S (0, 1)).image Prod.swap := by
    ext p
    simp only [neighbors, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, r, hr, heq⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      have : r = shift q (0, 1) := by
        apply Prod.ext
        · simpa [shift] using congrArg Prod.snd heq
        · simpa [shift] using congrArg Prod.fst heq
      simpa only [← this] using hr
    · rintro ⟨q, ⟨hq, hr⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, shift q (0, 1), hr, by simp [shift]⟩
  have hinj : Function.Injective (Prod.swap : Point → Point) := Prod.swap_injective
  simpa only [hneighbors, card_image_of_injective _ hinj] using h

private theorem boundary_lower (S : Finset Point) :
    4 * Real.sqrt (S.card : ℝ) ≤ boundary S := by
  classical
  let rows := (S.image Prod.snd).card
  let columns := (S.image Prod.fst).card
  have hsize : S.card ≤ columns * rows := by
    rw [← card_product]
    apply card_le_card
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have hsize' : (S.card : ℝ) ≤ (columns : ℝ) * rows := by exact_mod_cast hsize
  have hsum : 2 * (rows + columns) ≤ boundary S := by
    have hr : rows + (neighbors S (1, 0)).card ≤ S.card := projection_bound S
    have hc : columns + (neighbors S (0, 1)).card ≤ S.card := projection_bound_column S
    have hb := boundary_count S
    omega
  have hsum' : 2 * ((rows : ℝ) + columns) ≤ boundary S := by exact_mod_cast hsum
  have hnonneg : (0 : ℝ) ≤ (rows : ℝ) + columns := by positivity
  have hs := Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ S.card))
  have hroot := Real.sqrt_nonneg (S.card : ℝ)
  nlinarith [sq_nonneg ((rows : ℝ) - columns)]

private def keptEast (S : Finset Point) : Finset Point :=
  (neighbors S (1, 0)) \ squares S

private def retained (S : Finset Point) (p q : Point) : Prop :=
  (p ∈ keptEast S ∧ shift p (1, 0) = q) ∨
  (p ∈ neighbors S (0, 1) ∧ shift p (0, 1) = q)

private def retainedGraph (S : Finset Point) : SimpleGraph {p // p ∈ S} where
  Adj p q := retained S p q ∨ retained S q p
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨by
    intro p h
    rcases h with h | h <;> rcases h with h | h
    all_goals
      have hx := congrArg Prod.fst h.2
      have hy := congrArg Prod.snd h.2
      simp only [shift] at hx hy
      omega⟩

private theorem north_reachable (S : Finset Point) (p : {p // p ∈ S})
    (hp : shift p (0, 1) ∈ S) :
    (retainedGraph S).Reachable p ⟨shift p (0, 1), hp⟩ :=
  SimpleGraph.Adj.reachable (.inl (.inr ⟨mem_filter.mpr ⟨p.property, hp⟩, rfl⟩))

-- An omitted east edge can be replaced by going around the other sides
-- of its square. The replacement east edge lies one row higher.
private theorem east_reachable (S : Finset Point) (p q : {p // p ∈ S})
    (he : shift p (1, 0) = q) : (retainedGraph S).Reachable p q := by
  classical
  let height := (S.image Prod.snd).max' ⟨p.val.2, mem_image_of_mem _ p.property⟩
  have bound (a : {p // p ∈ S}) : a.val.2 ≤ height :=
    Finset.le_max' _ _ (mem_image_of_mem _ a.property)
  have step (k : ℕ) : ∀ (a b : {p // p ∈ S}),
      (height - a.val.2).toNat = k → shift a (1, 0) = b →
      (retainedGraph S).Reachable a b := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b hk hab
      by_cases ha : a.val ∈ squares S
      · have hn := (mem_filter.mp ha).2.2.1
        have hne := (mem_filter.mp ha).2.2.2
        have hbn : shift b (0, 1) ∈ S := by
          rw [← hab]
          simpa [shift] using hne
        let a' : {p // p ∈ S} := ⟨shift a (0, 1), hn⟩
        let b' : {p // p ∈ S} := ⟨shift b (0, 1), hbn⟩
        have he' : shift a' (1, 0) = b'.val := by
          change shift (shift a (0, 1)) (1, 0) = shift b (0, 1)
          rw [← hab]
          simp [shift]
        have hle := bound a'
        change a.val.2 + 1 ≤ height at hle
        have hlt : (height - a'.val.2).toNat < k := by
          change (height - (a.val.2 + 1)).toNat < k
          omega
        exact (north_reachable S a hn).trans
          ((ih _ hlt a' b' rfl he').trans (north_reachable S b hbn).symm)
      · exact SimpleGraph.Adj.reachable (.inl (.inl
          ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨a.property, hab ▸ b.property⟩, ha⟩, hab⟩))
  exact step _ p q rfl he

private theorem graph_connected (S : Finset Point) (hS : S.Nonempty)
    (hconn : clusterConnected S) : (retainedGraph S).Connected := by
  obtain ⟨p, hp⟩ := hS
  let : Nonempty {p // p ∈ S} := ⟨⟨p, hp⟩⟩
  refine ⟨?_⟩
  have singleStep (a b : {p // p ∈ S}) (d : Point) (hd : d ∈ steps)
      (he : shift a d = b) : (retainedGraph S).Reachable a b := by
    simp [steps] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact east_reachable S a b he
    · apply (east_reachable S b a ?_).symm
      rw [← he]
      simp [shift]
    · have hp' : shift a (0, 1) ∈ S := he.symm ▸ b.property
      have hab : (⟨shift a (0, 1), hp'⟩ : {p // p ∈ S}) = b := Subtype.ext he
      simpa only [hab] using north_reachable S a hp'
    · have hrev : shift b (0, 1) = a.val := by rw [← he]; simp [shift]
      have hp' : shift b (0, 1) ∈ S := hrev.symm ▸ a.property
      have hba : (⟨shift b (0, 1), hp'⟩ : {p // p ∈ S}) = a := Subtype.ext hrev
      simpa only [hba] using (north_reachable S b hp').symm
  intro u v
  have walk := hconn u.val u.property v.val v.property
  have go (q : Point) (hwalk : Relation.ReflTransGen (fun a b =>
      a ∈ S ∧ b ∈ S ∧ ∃ d ∈ steps, shift a d = b) u.val q) :
      ∀ hq : q ∈ S, (retainedGraph S).Reachable u ⟨q, hq⟩ := by
    induction hwalk with
    | refl => intro hq; exact SimpleGraph.Reachable.refl u
    | tail _ hStep ih =>
      obtain ⟨ha, hb, d, hd, he⟩ := hStep
      intro _
      exact (ih ha).trans (singleStep ⟨_, ha⟩ ⟨_, hb⟩ d hd he)
  exact go _ walk v.property

private theorem enough_retained (S : Finset Point) (hS : S.Nonempty)
    (hconn : clusterConnected S) :
    S.card ≤ (keptEast S).card + (neighbors S (0, 1)).card + 1 := by
  classical
  let G := retainedGraph S
  let edges (d : Point) (X : Finset Point) := X.image (fun p => s(p, shift p d))
  let candidates := edges (1, 0) (keptEast S) ∪ edges (0, 1) (neighbors S (0, 1))
  have hcard : G.edgeFinset.card ≤ candidates.card := by
    apply card_le_card_of_injOn (Sym2.map Subtype.val)
    · intro e he
      change e ∈ G.edgeFinset at he
      change Sym2.map Subtype.val e ∈ candidates
      induction e using Sym2.inductionOn with
      | hf p q =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        change retained S p q ∨ retained S q p at he
        rw [Sym2.map_mk]
        rcases he with (⟨hp, h⟩ | ⟨hp, h⟩) | (⟨hq, h⟩ | ⟨hq, h⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨p, hp, h ▸ rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨p, hp, h ▸ rfl⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨q, hq, by rw [h, Sym2.eq_swap]⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨q, hq, by rw [h, Sym2.eq_swap]⟩)
    · exact (Sym2.map.injective Subtype.val_injective).injOn
  have hcandidates : candidates.card ≤ (keptEast S).card + (neighbors S (0, 1)).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hconnCard := (graph_connected S hS hconn).card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, ← SimpleGraph.edgeFinset_card] at hconnCard
  change S.card ≤ G.edgeFinset.card + 1 at hconnCard
  omega

private theorem cycle_bound (S : Finset Point) (hS : S.Nonempty) (hconn : clusterConnected S) :
    S.card + (squares S).card ≤
      (neighbors S (1, 0)).card + (neighbors S (0, 1)).card + 1 := by
  have hsub : squares S ⊆ neighbors S (1, 0) := by
    intro p hp
    obtain ⟨hpS, hne, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpS, hne⟩
  have hsplit : (keptEast S).card + (squares S).card = (neighbors S (1, 0)).card :=
    card_sdiff_add_card_eq_card hsub
  have h := enough_retained S hS hconn
  omega

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ n : ℕ, 0 < n → ∀ S : Finset Point, S.card = n → clusterConnected S →
    (squares S).card = Int.floor ((Real.sqrt (n : ℝ) - 1) ^ 2) →
    ∀ T : Finset Point, T.card = n → clusterConnected T → boundary S ≤ boundary T
  intro n hn S hS hconn hfloor T hT _
  have hnonempty : S.Nonempty := card_pos.mp (hS ▸ hn)
  have hcycle := cycle_bound S hnonempty hconn
  have hs := boundary_count S
  have ht := boundary_count T
  have hcl : boundary S + 2 * (squares S).card ≤ 2 * n + 2 := by omega
  have hcl' : (boundary S : ℝ) + 2 * (squares S).card ≤ 2 * (n : ℝ) + 2 := by
    exact_mod_cast hcl
  have hf := Int.lt_floor_add_one ((Real.sqrt (n : ℝ) - 1) ^ 2)
  rw [← hfloor, Int.cast_natCast] at hf
  have hsqrt := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)
  have hlow := boundary_lower T
  rw [hT] at hlow
  have hlt : (boundary S : ℝ) < boundary T + 2 := by nlinarith
  have hlt' : boundary S < boundary T + 2 := by exact_mod_cast hlt
  omega
