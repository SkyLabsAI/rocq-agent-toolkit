  $ export WORKSPACE="$TESTDIR/../../../../.."
  $ export PATH="$WORKSPACE/_build/install/default/bin:$PATH"
  $ export ROCQPATH="$WORKSPACE/_build/install/default/lib/coq/user-contrib"
  $ export ROCQLIB="$WORKSPACE/_build/install/default/lib/coq"
  $ export OCAMLPATH="$WORKSPACE/_build/install/default/lib"
  $ export DUNE_CACHE=disabled

  $ mkdir deterministic_name && cd deterministic_name
  $ cat > dune-project <<EOF
  > (lang dune 3.26)
  > (using rocq 0.15)
  > EOF
  $ cat > dune <<EOF
  > (include_subdirs qualified)
  > (rocq.theory
  >  (name roq_agent_toolkit.cram.multi_task)
  >  (theories
  >   rocq-stdlib rocq-core.ltac2
  >   rocq-equations.core rocq-equations.prop rocq-equations.type))
  > EOF
  $ cp $TESTDIR/* .

  $ uv run rat ingest --verbose --output test.yaml test.v
  WARNING: No project name in the dune-project file, falling back to directory name deterministic_name.
  WARNING: The project does not seem to use git for versioning.
  INFO: Number of Rocq source files found: 1
  INFO: Only keeping the files passed on the command line.
  INFO: Found 4 tasks in test.v: Lemma:test, Lemma:test(1), Theorem:test, ...
  INFO: Total number of tasks: 4
  INFO: Total number of unique tasks: 4

  $ git init -b main > /dev/null
  $ git config user.name "Tester"
  $ git config user.email "tester@example.com"
  $ uv run rat ingest --verbose --output test.yaml test.v
  WARNING: No project name in the dune-project file, falling back to directory name deterministic_name.
  WARNING: No origin remote set, unable to find a git URL.
  WARNING: The current commit hash could not be determined.
  INFO: Number of Rocq source files found: 1
  INFO: Only keeping the files passed on the command line.
  INFO: Found 4 tasks in test.v: Lemma:test, Lemma:test(1), Theorem:test, ...
  INFO: Total number of tasks: 4
  INFO: Total number of unique tasks: 4

  $ git remote add origin git@github.com:example/example.git
  $ uv run rat ingest --verbose --output test.yaml test.v
  WARNING: No project name in the dune-project file, falling back to directory name deterministic_name.
  WARNING: The current commit hash could not be determined.
  INFO: Number of Rocq source files found: 1
  INFO: Only keeping the files passed on the command line.
  INFO: Found 4 tasks in test.v: Lemma:test, Lemma:test(1), Theorem:test, ...
  INFO: Total number of tasks: 4
  INFO: Total number of unique tasks: 4

  $ git add dune dune-project test.v
  $ git commit -m "Test." > /dev/null
  $ uv run rat ingest --verbose --output test.yaml test.v
  WARNING: No project name in the dune-project file, falling back to directory name deterministic_name.
  INFO: Number of Rocq source files found: 1
  INFO: Only keeping the files passed on the command line.
  INFO: Found 4 tasks in test.v: Lemma:test, Lemma:test(1), Theorem:test, ...
  INFO: Total number of tasks: 4
  INFO: Total number of unique tasks: 4
