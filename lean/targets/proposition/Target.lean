import Mathlib

def wishpool_target_prop : Prop :=
  let latticeSteps : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
  let shiftVertex (point direction : ℤ × ℤ) : ℤ × ℤ :=
    (point.1 + direction.1, point.2 + direction.2)
  let connectedCluster (cluster : Finset (ℤ × ℤ)) : Prop :=
    ∀ p ∈ cluster, ∀ q ∈ cluster,
      Relation.ReflTransGen
        (fun a b =>
          a ∈ cluster ∧ b ∈ cluster ∧
          ∃ direction ∈ latticeSteps, shiftVertex a direction = b) p q
  let fourCycleCount (cluster : Finset (ℤ × ℤ)) : ℕ :=
    (cluster.filter (fun point =>
      shiftVertex point (1, 0) ∈ cluster ∧
      shiftVertex point (0, 1) ∈ cluster ∧
      shiftVertex point (1, 1) ∈ cluster)).card
  let boundaryEdgeCount (cluster : Finset (ℤ × ℤ)) : ℕ :=
    ((cluster.product latticeSteps).filter (fun edgeData =>
      shiftVertex edgeData.1 edgeData.2 ∉ cluster)).card
  ∀ (n : ℕ), 0 < n →
    ∀ (cluster : Finset (ℤ × ℤ)), cluster.card = n → connectedCluster cluster →
      (fourCycleCount cluster : ℤ) = Int.floor ((Real.sqrt (n : ℝ) - 1) ^ 2) →
      ∀ (competitor : Finset (ℤ × ℤ)),
        competitor.card = n → connectedCluster competitor →
        boundaryEdgeCount cluster ≤ boundaryEdgeCount competitor
