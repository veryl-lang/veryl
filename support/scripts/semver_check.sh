#!/bin/bash
# Usage: semver_check.sh <package> <prev_version> <new_version>
#
# cargo-release does not write the bumped version before the hook in a dry run, so
# cargo-semver-checks would compare against the unchanged manifest version and
# reject any intended breaking release. Derive the release type from the versions
# cargo-release reports instead, following Cargo's rule that the first non-zero
# component is the compatibility boundary.

set -eu

package=$1
IFS=. read -r prev_major prev_minor _ <<< "$2"
IFS=. read -r new_major new_minor _ <<< "$3"

if [ "$prev_major" != "$new_major" ]; then
    release_type=major
elif [ "$prev_major" = "0" ] && [ "$prev_minor" != "$new_minor" ]; then
    release_type=major
elif [ "$prev_minor" != "$new_minor" ] || [ "$prev_major" = "0" ]; then
    release_type=minor
else
    release_type=patch
fi

exec cargo semver-checks check-release --package "$package" --release-type "$release_type"
